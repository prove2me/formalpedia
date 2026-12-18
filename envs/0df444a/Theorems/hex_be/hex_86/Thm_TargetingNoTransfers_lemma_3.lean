-- Prove2me | Theorems.hex_be.hex_86.Thm_TargetingNoTransfers_lemma_3
-- name    : TargetingNoTransfers.lemma_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:16.645973+00:00
-- url     : https://prove2.me/theorems/be8650b0-8b19-51d6-a08e-c6db7b8f480e
-- title:
--   Lemma 3 — dual certificates can be taken regionwise, supported in R_j ∩ (Γ_j × Γ_j)
-- statement:
--   Under the standing assumptions, with $(q,x)$ the pure option mechanism: if a dual certificate for $U_{\mathrm{pure}}$ exists, then there is a dual certificate $(\bar\gamma_1,\dots,\bar\gamma_N)$ with $\bar\gamma_j\in M_+(R_j)$ and $\operatorname{supp}\bar\gamma_j\subseteq R_j\cap(\Gamma_j\times\Gamma_j)$ for every $j$.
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
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Lemma 3, p. 36

import Mathlib
import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open MeasureTheory

namespace TargetingNoTransfers

/-- **Lemma 3** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Lemma 3, p. 36). If a dual certificate for `U_pure` exists, then there is a
dual certificate `(γ̄_1, …, γ̄_N)` with `γ̄_j ∈ M_+(R_j)` and `supp(γ̄_j) ⊆ R_j ∩ (Γ_j × Γ_j)` for
every `j`.

**Formalization Note.** The support condition is `γ̄_j((R_j ∩ (Γ_j × Γ_j))ᶜ) = 0`; the set is
closed, so this is the closed-support inclusion.
-/
theorem lemma_3 {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x)
    (hcert : ∃ γ : Fin N → Measure (Pt N × Pt N), IsDualCertificate P q γ) :
    ∃ γ : Fin N → Measure (Pt N × Pt N), IsRegionwiseCertificate P q γ := by sorry

end TargetingNoTransfers
