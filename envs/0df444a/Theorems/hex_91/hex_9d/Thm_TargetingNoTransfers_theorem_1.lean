-- Prove2me | Theorems.hex_91.hex_9d.Thm_TargetingNoTransfers_theorem_1
-- name    : TargetingNoTransfers.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:07:37.637978+00:00
-- url     : https://prove2.me/theorems/919df13d-25bd-5e4b-945e-6737803da115
-- title:
--   Theorem 1 — the pure option mechanism is optimal iff the rent measure preprocesses into regional measures with ≻_i-monotone transports
-- statement:
--   Let the primitives $(\lambda,g,s)$ satisfy the standing assumptions and let $(q,x)$ be the pure option mechanism, with regions $\Gamma_i$, chosen-good component $\theta^*$, supply costs $c=J^{-1}A$ and rent measure $\mu$. Then $x$ is optimal in Problem 1 if and only if there exist finite signed Borel measures $\tilde\mu_1,\dots,\tilde\mu_N$, $\tilde\mu_i$ on $\Gamma_i$, such that
--   1. (**preprocessing**) for every continuous convex $U:\Gamma\to\mathbb R_+$, $\displaystyle\int_\Gamma\frac{U(\theta)}{\theta^*(\theta)}\,d\mu(\theta)\le\sum_{i=1}^N\int_{\Gamma_i}\frac{U(\theta)}{\theta_i}\,d\tilde\mu_i(\theta)$;
--   2. (**regionwise transport**) for each $i$ there is a $\succ_i$-monotone transport plan from $\tilde\mu_i^-$ to $\tilde\mu_i^+$.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: the pure option mechanism (unique by Fact 1) and its regions Γ_i, θ*, c, µ → a hypothesis IsPureOptionMech P.G P.s q x; Γ_i, θ*, c, µ are built from this q; reason: Fact 1: the mechanism exists and q is unique, x unique up to a G-null set of ties; every tie-breaking is feasible with the same welfare
--   - encoding: θ*(θ) on indifference boundaries: any measurable tie-breaking rule → ties broken towards the lowest index (thetaStar); reason: the rent measure gives indifference boundaries zero mass (p. 35), so no statement depends on the rule; the lowest-index rule is one admissible choice
--   - reading: transport plan π supported on {(x, y) : x ⪯ y} → π concentrated on {(x, y) ∈ Γ_i × Γ_i : y ≻_i x} (π of the complement is 0); reason: on Γ_i × Γ_i (θ_i ≥ θ⁰_i > 0) this set is closed, so concentration and closed support coincide
--   - encoding: finite signed Borel measures µ̃_i defined on Γ_i, integrals ∫ f dµ for signed µ → SignedMeasure on R^N whose restriction to Γ_iᶜ vanishes; ∫ f dµ = ∫ f dµ⁺ − ∫ f dµ⁻ (Jordan parts); reason: Lean convention; same measures and integrals
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Theorem 1, p. 16

import Mathlib
import Definitions.hex_28.hex_05.Def_TargetingNoTransfers_Transport

open MeasureTheory

namespace TargetingNoTransfers

/-- **Theorem 1** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Theorem 1, p. 16). The pure option mechanism is optimal if and only if
there exist finite signed Borel measures `μ̃_1, …, μ̃_N`, `μ̃_i` on `Γ_i`, such that
(1) *preprocessing*: `∫_Γ U/θ* dµ ≤ ∑_i ∫_{Γ_i} U/θ_i dμ̃_i` for every continuous convex
`U : Γ → ℝ_+`, and (2) *regionwise transport*: for each `i` there is a `≻_i`-monotone transport
plan from `μ̃_i⁻` to `μ̃_i⁺`.

**Formalization Note.**
* Primitives `(λ, g, s)` are abstract and satisfy the standing assumptions (`P.Standing`:
  `N ≥ 2`, `s ≫ 0`, Assumption 1 with the weak gradient and the trace of `g`, `λ` measurable,
  bounded, `≥ 0`, `> 0` `G`-a.e.); every `F`-derived triple is one.
* `(q, x)` is the pure option mechanism (unique up to `G`-null ties, Fact 1); `Γ_i`, `θ*`, `c`
  and `µ` are built from its `q`. Optimality is over all allocation rules feasible in Problem 1
  ((IC') pointwise for every pair of types, (S')).
* `PreprocTransport P q` is the right-hand side: `μ̃_i` vanish off `Γ_i`, preprocessing over all
  `U` continuous, convex, nonnegative on `Γ`, and for each `i` a monotone transport plan on `Γ_i`
  from the negative to the positive Jordan part of `μ̃_i`, moving mass toward `e_i`.
-/
theorem theorem_1 {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    IsOptimal1 P.G P.lam P.s x ↔ PreprocTransport P q := by sorry

end TargetingNoTransfers
