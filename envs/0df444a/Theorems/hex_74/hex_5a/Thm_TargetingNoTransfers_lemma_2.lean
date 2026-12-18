-- Prove2me | Theorems.hex_74.hex_5a.Thm_TargetingNoTransfers_lemma_2
-- name    : TargetingNoTransfers.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:48.578284+00:00
-- url     : https://prove2.me/theorems/745adb53-cc88-5d95-bbe3-b504e88dc683
-- title:
--   Lemma 2 — the objective of (18) is ∫U/θ* dµ + c·s, µ(Γ_i) = 0, and U_pure has value 0
-- statement:
--   Under the standing assumptions, with $(q,x)$ the pure option mechanism and $c=J^{-1}A$:
--   1. for every $U\in\mathcal U$, $\int_\Gamma\lambda Ug\,d\theta-c\cdot(\int_\Gamma x_Ug\,d\theta-s)=\int_\Gamma\frac{U}{\theta^*}\,d\mu+c\cdot s$ (19), with $\mu$ the rent measure (4);
--   2. $\mu(\Gamma_i)=0$ for every $i$ (20);
--   3. $\int_\Gamma\frac{U_{\mathrm{pure}}}{\theta^*}\,d\mu=\sum_iq_i\,\mu(\Gamma_i)=0$ (21).
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: the pure option mechanism (unique by Fact 1) and its regions Γ_i, θ*, c, µ → a hypothesis IsPureOptionMech P.G P.s q x; Γ_i, θ*, c, µ are built from this q; reason: Fact 1: the mechanism exists and q is unique, x unique up to a G-null set of ties; every tie-breaking is feasible with the same welfare
--   - encoding: θ*(θ) on indifference boundaries: any measurable tie-breaking rule → ties broken towards the lowest index (thetaStar); reason: the rent measure gives indifference boundaries zero mass (p. 35), so no statement depends on the rule; the lowest-index rule is one admissible choice
--   - encoding: finite signed Borel measures µ̃_i defined on Γ_i, integrals ∫ f dµ for signed µ → SignedMeasure on R^N whose restriction to Γ_iᶜ vanishes; ∫ f dµ = ∫ f dµ⁺ − ∫ f dµ⁻ (Jordan parts); reason: Lean convention; same measures and integrals
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Lemma 2, p. 34

import Mathlib
import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open MeasureTheory

namespace TargetingNoTransfers

/-- **Lemma 2** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Lemma 2, p. 34). Let `c = J⁻¹A`. Up to the constant `c · s`, the objective
of (18) is `∫_Γ U/θ* dµ` (19), with `µ` the rent measure (4). Moreover `µ(Γ_i) = 0` for all `i`
(20), and consequently `∫_Γ U_pure/θ* dµ = ∑_i q_i µ(Γ_i) = 0` (21).

**Formalization Note.** For every `U ∈ 𝒰` (the domain of (18)): objective of (18) at `U` equals
`∫ U/θ* dµ + c · s`. The integral against the signed measure `µ` is `∫ dµ⁺ − ∫ dµ⁻`.
-/
theorem lemma_2 {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∀ U : Pt N → ℝ, InUcal U →
      lagrangian18 P q U =
        sint (rentMeasure P q) (fun θ => U θ / thetaStar q θ) + dot (costVec P q) P.s) ∧
    (∀ i, rentMeasure P q (region q i) = 0) ∧
    sint (rentMeasure P q) (fun θ => Upure q θ / thetaStar q θ) =
      ∑ i, q i * rentMeasure P q (region q i) ∧
    sint (rentMeasure P q) (fun θ => Upure q θ / thetaStar q θ) = 0 := by sorry

end TargetingNoTransfers
