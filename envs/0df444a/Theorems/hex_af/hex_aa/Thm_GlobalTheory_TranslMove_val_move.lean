-- Prove2me | Theorems.hex_af.hex_aa.Thm_GlobalTheory_TranslMove_val_move
-- name    : GlobalTheory.TranslMove.val_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:00.443511+00:00
-- url     : https://prove2.me/theorems/afaa6d05-a45b-4a4c-9ffa-6d076b6aea1b
-- title:
--   Transl Move: val move
-- statement:
--   The Transl Move construction uses the val move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsIsUUOver.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsIsUUOver.lean#L41-L47

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TranslMove
variable {X X' Y Y' : Scheme.{0}} {L₀ : LB X} {L₁ : LB X'} {F : X' ⟶ X}

theorem GlobalTheory.TranslMove.val_move {w : LB.Iso L₁ (L₀.pull F)} {K : Type} [Fintype K] {φ₁ : K → (Y' ⟶ X')} {φ₀ : K → (Y ⟶ X)}
    {ε : K → ℤ} {a : LB.Gen (LB.LinComb L₁ φ₁ ε)} {t : LB.Gen (LB.LinComb L₀ φ₀ ε)} {h : Y' ⟶ Y}
    (hc : ∀ k, φ₁ k ≫ F = h ≫ φ₀ k) (H : PMaps w φ₁ φ₀ ε a t h) {Z : Scheme.{0}} (r : Z ⟶ Y') {z : Z} {J₀ J}
    (hJ₀ : Good L₀ z J₀) (hJ : Good L₁ z J) :
    val t (r ≫ h) z J₀ = (∏ k, wv w z J₀ J (r ≫ φ₁ k) ^ ε k) * val a r z J := by sorry
