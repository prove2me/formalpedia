-- Prove2me | Theorems.hex_7a.hex_7b.Thm_GlobalTheory_FramePartialLawTwo_corr_iff_of_val
-- name    : GlobalTheory.FramePartialLawTwo.corr_iff_of_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:39:18.956753+00:00
-- url     : https://prove2.me/theorems/7a7bdead-b73d-4621-8bdf-8ba97ffe8228
-- title:
--   Frame Partial Law Two: corr iff of val
-- statement:
--   The Frame Partial Law Two construction uses the corr iff of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameSecondPartialLawIffPullback.lean#L186-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameSecondPartialLawIffPullback.lean#L186-L205

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FramePartialLawTwo

theorem GlobalTheory.FramePartialLawTwo.corr_iff_of_val {X X' Y : Scheme.{0}} {L : LB X} {L' : LB X'} (hL : L.IsLB) (hL' : L'.IsLB)
    {K₁ K₂ K₃ K₄ : Type} [Fintype K₁] [Fintype K₂] [Fintype K₃] [Fintype K₄]
    {φ₁ : K₁ → (Y ⟶ X)} {ε₁ : K₁ → ℤ} {φ₂ : K₂ → (Y ⟶ X)} {ε₂ : K₂ → ℤ}
    {φ₃ : K₃ → (Y ⟶ X')} {ε₃ : K₃ → ℤ} {φ₄ : K₄ → (Y ⟶ X')} {ε₄ : K₄ → ℤ}
    {a : LB.Gen (LB.LinComb L φ₁ ε₁)} {b : LB.Gen (LB.LinComb L φ₂ ε₂)}
    {a' : LB.Gen (LB.LinComb L' φ₃ ε₃)} {b' : LB.Gen (LB.LinComb L' φ₄ ε₄)}
    (h : ∀ (y : Y) J J', Good L y J → Good L' y J' →
      ∃ c, val a (𝟙 Y) y J = c * val a' (𝟙 Y) y J' ∧ val b (𝟙 Y) y J = c * val b' (𝟙 Y) y J') :
    LB.Gen.Corr L _ _ _ _ a b ↔ LB.Gen.Corr L' _ _ _ _ a' b' := by sorry
