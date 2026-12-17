-- Prove2me | Theorems.hex_4b.hex_f9.Thm_TargetingNoTransfers_lemma_4
-- name    : TargetingNoTransfers.lemma_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:07:36.104498+00:00
-- url     : https://prove2.me/theorems/4bf9e9a2-c765-5736-a457-e66666d842a2
-- title:
--   Lemma 4 — regionwise certificates exist iff the preprocessing and regionwise transport conditions hold
-- statement:
--   Under the standing assumptions, with $(q,x)$ the pure option mechanism: a regionwise dual certificate exists if and only if there are finite signed measures $\tilde\mu_1,\dots,\tilde\mu_N$, $\tilde\mu_i$ on $\Gamma_i$, satisfying the preprocessing and regionwise transport conditions of Theorem 1.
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
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Lemma 4, p. 36

import Mathlib
import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
import Definitions.hex_28.hex_05.Def_TargetingNoTransfers_Transport

open MeasureTheory

namespace TargetingNoTransfers

/-- **Lemma 4** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Lemma 4, p. 36). A regionwise dual certificate exists if and only if there
exist finite signed measures `μ̃_1, …, μ̃_N`, `μ̃_i` on `Γ_i`, satisfying the preprocessing and
regionwise transport conditions of Theorem 1.

**Formalization Note.** A regionwise certificate is a dual certificate with
`supp γ_j ⊆ R_j ∩ (Γ_j × Γ_j)` (Lemma 3); the right-hand side is that of Theorem 1.
-/
theorem lemma_4 {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∃ γ : Fin N → Measure (Pt N × Pt N), IsRegionwiseCertificate P q γ) ↔
      PreprocTransport P q := by sorry

end TargetingNoTransfers
