-- Prove2me | Theorems.hex_bb.hex_47.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isLE
-- name    : WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isLE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:23.724235+00:00
-- url     : https://prove2.me/theorems/bb47ec04-d995-5a86-8617-5cfd18bbf890
-- title:
--   Compactly supported pushforward of constants is bounded
-- statement:
--   Here `lerayShriekAb j p` $=Rp_*\circ j_!$ is compactly supported pushforward along an open $j:X\to P$ followed by $p:P\to S$, and `constantLevelComplex ℓ X` the system of constant sheaves $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ in degree 0. For $p$ proper and locally projective over a perfect field, fibres of $X$ of dimension at most $e$ and $\ell$ invertible, $Rp_*j_!\Lambda_\nu$ is concentrated in degrees $\le2e$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isLE {K : Type} [Field K] [PerfectField K]
    {X Y P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) [IsProper p]
    [IsLocallyNoetherian Y] (hp : LocallyProjective K p)
    (e ℓ : ℕ) [Fact ℓ.Prime] (he : ∀ y : Y, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {y}) ≤ e)
    (hℓ : IsUnit (ℓ : Γ(Y, ⊤))) (ν : ℕ) :
    ((constantLevelComplex ℓ X ⋙ lerayShriekAb j p).obj ν).IsLE (2 * (e : ℤ)) := by sorry
