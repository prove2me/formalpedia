-- Prove2me | Theorems.hex_62.hex_26.Thm_TargetingNoTransfers_proposition_5
-- name    : TargetingNoTransfers.proposition_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:05:26.538422+00:00
-- url     : https://prove2.me/theorems/6226da9e-100b-52ad-9645-62faca328339
-- title:
--   Proposition 5 — CEUI with at least two active groups is not generically optimal
-- statement:
--   Let group primitives $((\lambda^*_r,g^*_r)_{r=1}^R,s^*)$ satisfy the standing assumptions of Section 9 (Assumption 2, $s^*\gg0$), with $g^*_r\in C^2(\Gamma)$ and $\lambda^*_r\in C^1(\Gamma)$. Then the property "some CEUI with at least two active groups solves Problem 2" does not hold generically at these primitives (Definition 10); prices and budgets may vary with the perturbation.
--
--   Differences from the source:
--   - generalization: group weights λ_r(θ) = E[Σ_j V_j | r, Θ = θ] and type laws G_r derived from the groups' value distributions → abstract group primitives (π_r, λ_r, g_r, s) satisfying the Section 9 standing assumptions; reason: every value-derived family has these properties (bounded λ_r because values are bounded); the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - reading: λ_r : Γ → R_+ the expected scale of values in group r (Section 9) → λ_r measurable, nonnegative and bounded on Γ (GroupPrimitives.Standing); reason: groupwise analogue of the baseline's bounded λ (p. 10; values are bounded); it makes v_ri the finite supremum printed
--   - encoding: Assumption 2: Θ_B has a density g_{r,B} with g_{r,B} and its first weak derivatives square-integrable → existence of g_{r,B} (w.r.t. the normalized (|B|−1)-dimensional Hausdorff measure on the face Γ_B) and of a weak gradient along Γ_B in L², characterized by the weak-derivative identity; reason: Mathlib has no Sobolev spaces; this is the definition of H¹ on the face
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: C^k(Γ) functions and their norms ‖·‖_{C^k(Γ)} → restrictions to Γ of C^k functions on R^N; ckNorm k f = Σ_{j≤k} sup_Γ ‖D^j f restricted to TH‖; reason: every C^k(Γ) function on the polytope Γ extends (Whitney); the norm uses intrinsic derivatives only, so it depends only on f on Γ
--   - reading: 'admissible primitive vector' (undefined in the paper) → primitives satisfying the standing assumptions (Primitives.Standing, resp. GroupPrimitives.Standing); reason: the captain brief records this reading; it is the only notion of admissibility the paper uses
--   - encoding: Definition 10 genericity with the product topology on [C¹(Γ) × C²(Γ)]^R × R^N (footnote 8) → IsGenericAt: open and dense in N_ε for the distance Σ_r(‖l_r − l'_r‖_{C¹} + ‖h_r − h'_r‖_{C²}) + ‖Δs − Δs'‖; reason: this sum of norms induces the product topology
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Proposition 5, p. 29

import Mathlib
import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups

open MeasureTheory

namespace TargetingNoTransfers

/-- **Proposition 5** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Proposition 5, p. 29). A CEUI mechanism (with at least two active
groups) is not generically optimal at any primitives `((λ*_r, g*_r)_r, s*)` satisfying
Assumption 2, with `g*_r ∈ C²(Γ)`, `λ*_r ∈ C¹(Γ)` and `s* ≫ 0`.

**Formalization Note.**
* The property is "some CEUI `(p, b, x)` with at least two active groups (`b_r > 0`) has an
  allocation `x` solving Problem 2"; the conclusion is the negation of Definition 10
  (`IsGenericAt`) for it. Prices and budgets may vary with the perturbation.
* `g*_r ∈ C²(Γ)`, `λ*_r ∈ C¹(Γ)`: each agrees on `Γ` with a `C²` (resp. `C¹`) function on `ℝ^N`.
-/
theorem proposition_5 {N R : ℕ} (GP₀ : GroupPrimitives N R) (hGP : GP₀.Standing)
    (hg : ∀ r, ∃ g : Pt N → ℝ, ContDiff ℝ 2 g ∧ ∀ θ ∈ simplex N, g θ = GP₀.g r θ)
    (hlam : ∀ r, ∃ l : Pt N → ℝ, ContDiff ℝ 1 l ∧ ∀ θ ∈ simplex N, l θ = GP₀.lam r θ) :
    ¬ IsGenericAt GP₀ (fun GP => ∃ (p : Pt N) (b : Fin R → ℝ) (x : Fin R → Pt N → Pt N),
      IsCEUI GP p b x ∧ 2 ≤ (Finset.univ.filter (fun r => 0 < b r)).card ∧
        IsOptimal2 GP x) := by sorry

end TargetingNoTransfers
