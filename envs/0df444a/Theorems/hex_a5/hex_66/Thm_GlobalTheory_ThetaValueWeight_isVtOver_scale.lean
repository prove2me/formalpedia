-- Prove2me | Theorems.hex_a5.hex_66.Thm_GlobalTheory_ThetaValueWeight_isVtOver_scale
-- name    : GlobalTheory.ThetaValueWeight.isVtOver_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:21:48.279973+00:00
-- url     : https://prove2.me/theorems/a5665d92-db14-5b81-ac07-6fdf1fc6462d
-- title:
--   Theta Value Weight: is Vt Over scale
-- statement:
--   The Theta Value Weight construction uses the is Vt Over scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaValueWeightTriangularFrame.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaValueWeightTriangularFrame.lean#L88-L94

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_c3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHomStatement
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSectionStatement
import Definitions.hex_b7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChangeStatement
import Definitions.hex_f7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueWeightTriangularFrame
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaValueWeight
variable {X : Scheme.{0}} (A : Over X) [GrpObj A]
variable [IsCommMonObj A] (L : RigLB A)

theorem GlobalTheory.ThetaValueWeight.isVtOver_scale {N : ℕ} {T : Over X} {ok : (T ⟶ A) → Prop} {s s₀ : LB.Sec (LPow A L.L 1 T)} {t : T ⟶ A}
    {F : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T)} (r : Γ(T.left, ⊤)) (hs : ∀ j, s₀.f j = liftFun A _ r * s.f j)
    (h : IsVtOver A L N ok s t F) : IsVtOver A L N ok s₀ t (scaleSec A r F) := by sorry
