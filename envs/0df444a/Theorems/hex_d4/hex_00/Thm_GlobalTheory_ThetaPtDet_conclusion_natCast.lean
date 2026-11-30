-- Prove2me | Theorems.hex_d4.hex_00.Thm_GlobalTheory_ThetaPtDet_conclusion_natCast
-- name    : GlobalTheory.ThetaPtDet.conclusion_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:01:41.852079+00:00
-- url     : https://prove2.me/theorems/d4001ec0-96b6-59fd-a019-a4f9ad78bd5b
-- title:
--   Theta Pt Det: conclusion nat Cast
-- statement:
--   The Theta Pt Det construction uses the conclusion nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/EndDeterminedOnTorsion.lean#L198-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/EndDeterminedOnTorsion.lean#L198-L203

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaPtDet
open scoped CategoryTheory.Obj

theorem GlobalTheory.ThetaPtDet.conclusion_natCast {S : Scheme.{0}} (P P' : PolAV S) (φ : P.A ≅ P'.A) (hφ : IsPolIso P P' φ)
    {O : Type} [Ring O] [StarRing O] (ρ : P.OAct O) (ρ' : P'.OAct O) (m : ℕ) :
    ρ.act (m : O) ≫ φ.hom = φ.hom ≫ ρ'.act (m : O) := by sorry
