-- Prove2me | Theorems.hex_79.hex_1f.Thm_TargetingNoTransfers_proposition_7
-- name    : TargetingNoTransfers.proposition_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:13.521267+00:00
-- url     : https://prove2.me/theorems/791f601f-9b5f-5290-ba4f-39058d457b2e
-- title:
--   Proposition 7 — U_pure solves (16) iff it solves the Lagrangian relaxation (18) with c = J⁻¹A
-- statement:
--   Under the standing assumptions, with $(q,x)$ the pure option mechanism and $U_{\mathrm{pure}}(\theta)=\max_i\theta_iq_i$: $U_{\mathrm{pure}}$ solves (16), $\sup_{U\in\mathcal U}\int_\Gamma\lambda Ug\,d\theta$ subject to $\int_\Gamma x_Ug\,d\theta\le s$, if and only if $U_{\mathrm{pure}}$ solves (18), $\max_{U\in\mathcal U}\{\int_\Gamma\lambda Ug\,d\theta-c\cdot(\int_\Gamma x_Ug\,d\theta-s)\}$ with $c=J^{-1}A$.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: the pure option mechanism (unique by Fact 1) and its regions Γ_i, θ*, c, µ → a hypothesis IsPureOptionMech P.G P.s q x; Γ_i, θ*, c, µ are built from this q; reason: Fact 1: the mechanism exists and q is unique, x unique up to a G-null set of ties; every tie-breaking is feasible with the same welfare
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Proposition 7, p. 34

import Mathlib
import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open MeasureTheory

namespace TargetingNoTransfers

/-- **Proposition 7** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Proposition 7, p. 34). `U_pure` solves (16) if and only if `U_pure`
solves (18): `max_{U ∈ 𝒰} {∫_Γ λ U g dθ − c · (∫_Γ x_U g dθ − s)}`, `c = J⁻¹A`.

**Formalization Note.** `U_pure = max_i θ_i q_i` for the pure option mechanism `(q, x)`;
(16) is `sup_{U ∈ 𝒰} ∫_Γ λ U g dθ` subject to `∫_Γ x_U g dθ ≤ s`.
-/
theorem proposition_7 {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    Solves16 P q ↔ Solves18 P q := by sorry

end TargetingNoTransfers
