-- Prove2me | Theorems.hex_66.hex_a3.Thm_CompanionTheory_D_Inhab_IsDataInh_foldr_ofFn_smul
-- name    : CompanionTheory.D.Inhab.IsDataInh.foldr_ofFn_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:12:56.037229+00:00
-- url     : https://prove2.me/theorems/66a34c82-69a9-5c24-96ee-7b6fb098a298
-- title:
--   Is Data Inh: foldr of Fn smul
-- statement:
--   The Is Data Inh construction uses the foldr of Fn smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L21-L26

import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_a0.hex_fc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_IsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.IsDataInh
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5

theorem CompanionTheory.D.Inhab.IsDataInh.foldr_ofFn_smul {X : Type*} [AddCommGroup X] [Module ℂ X] :
    ∀ (t : ℕ) (c : Fin t → ℂ) (x : X),
      (List.ofFn fun j : Fin t => fun y : X => c j • y).foldr (fun T h => T h) x = (∏ j, c j) • x
  := by sorry
