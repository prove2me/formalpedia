-- Prove2me | Theorems.hex_c6.hex_7e.Thm_CasiniHuerta_Current_poincare_form
-- name    : CasiniHuerta.Current.poincare_form
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:47.342352+00:00
-- url     : https://prove2.me/theorems/c67ece64-e41c-44e7-a119-8c427eb8a78f
-- title:
--   Eq. (15) — Poincaré invariance forces the bi-current into the two-function form
-- statement:
--   Let $D\ge2$ and let $J(x,y) = (J^{\mu\nu}(x,y))$ be a real symmetric $D\times D$ matrix (upper indices) given for every pair of space-like separated points $x, y$ of Minkowski space $\mathbb R^{1,D-1}$, which is translation invariant, $J(x+a,y+a) = J(x,y)$, and Lorentz covariant, $J(\Lambda x,\Lambda y) = \Lambda J(x,y)\Lambda^{\mathsf T}$. Then there are functions $F, G$ of $l = \sqrt{(x-y)^2}$ such that for all space-like separated $x, y$
--   $$J^{\mu\nu}(x,y) = \frac{(x-y)^\mu(x-y)^\nu}{(x-y)^{2D}}\,G\big(\sqrt{(x-y)^2}\big) - \frac{g^{\mu\nu}}{(x-y)^{2(D-1)}}\,F\big(\sqrt{(x-y)^2}\big). \qquad (15)$$
--   This holds
--
--   1. for $D\ge3$, assuming covariance under the proper orthochronous Lorentz group $SO^+(1,D-1)$ only;
--   2. for $D = 2$, assuming covariance under the full Lorentz group $O(1,1)$.
--
--   This is the step from the abstract flux representation (13) of an extensive mutual information to the two dimensionless functions $F, G$ on which all of Section 3 rests.
--
--   Differences from the source:
--   - reading: Poincaré invariance (in D = 2) → covariance under the full Lorentz group O(1,1), including time reversal and parity; reason: the Poincaré group in its full form contains these; with SO⁺(1,1) alone the claim fails: J^{μν} = f(l)(s^μ t^ν + t^μ s^ν) with t^μ = ε^μ_ν s^ν is symmetric and SO⁺(1,1)-covariant but not of the form (15)
--   - generalization: Poincaré invariance (in D ≥ 3) → covariance under SO⁺(1, D−1) only; reason: a weaker hypothesis: every fully Poincaré-covariant J satisfies it, and for D ≥ 3 SO⁺(1, D−1) already acts transitively on each level set of s·s > 0 with stabilizer acting irreducibly
--   - encoding: J^{μν}(x, y) defined on space-like separated pairs → a total function on all pairs; hypotheses and conclusion only at space-like separated pairs; reason: values at other pairs are never used
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 4 (PDF 4), Eq. (15) ('The Poincaré invariance then gives')

import Mathlib
import Definitions.hex_f5.hex_1c.Def_CasiniHuerta_Current_Minkowski
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent

open Matrix

namespace CasiniHuerta.Current

/-- arXiv:0812.1773v2, Eq. (15), p. 4 (PDF 4). Let `J(x, y)` be a symmetric tensor `J^{μν}(x, y)`
(upper indices) defined for space-like separated points `x, y` of Minkowski space `ℝ^{1,D-1}`,
translation invariant and Lorentz covariant, `J(Λx, Λy) = Λ J(x, y) Λᵀ`. Then there are functions
`F, G` of `l = √((x-y)²)` with
`J^{μν}(x, y) = (x-y)^μ (x-y)^ν G(l) / (x-y)^{2D} - g^{μν} F(l) / (x-y)^{2(D-1)}`
for all space-like separated `x, y`:
1. for `D ≥ 3`, assuming covariance under the proper orthochronous Lorentz group `SO⁺(1, D-1)`;
2. for `D = 2`, assuming covariance under the full Lorentz group `O(1, 1)`.

Formalization Note: `J` is a total function; all hypotheses and the conclusion concern only
space-like separated pairs. -/
theorem poincare_form (D : ℕ) [NeZero D] (hD : 2 ≤ D)
    (J : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (hsymm : ∀ x y, IsSpacelike (x - y) → (J x y)ᵀ = J x y)
    (htrans : ∀ x y a, IsSpacelike (x - y) → J (x + a) (y + a) = J x y) :
    (3 ≤ D →
      (∀ Λ : Matrix (Fin D) (Fin D) ℝ, IsProperOrthochronous Λ → ∀ x y, IsSpacelike (x - y) →
        J (Λ *ᵥ x) (Λ *ᵥ y) = Λ * J x y * Λᵀ) →
      ∃ F G : ℝ → ℝ, ∀ x y, IsSpacelike (x - y) → ∀ μ ν, J x y μ ν = biCurrent D F G (x - y) μ ν) ∧
    (D = 2 →
      (∀ Λ : Matrix (Fin D) (Fin D) ℝ, IsLorentz Λ → ∀ x y, IsSpacelike (x - y) →
        J (Λ *ᵥ x) (Λ *ᵥ y) = Λ * J x y * Λᵀ) →
      ∃ F G : ℝ → ℝ, ∀ x y, IsSpacelike (x - y) → ∀ μ ν, J x y μ ν = biCurrent D F G (x - y) μ ν) := by sorry

end CasiniHuerta.Current
