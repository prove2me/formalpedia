-- Prove2me | Theorems.hex_b9.hex_6b.Thm_CompanionTheory_D_Inhab_IsDataInh_capRep_const
-- name    : CompanionTheory.D.Inhab.IsDataInh.capRep_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:12:42.12675+00:00
-- url     : https://prove2.me/theorems/b96b5362-ae66-5a1e-8ae5-bb99b81b7d51
-- title:
--   Is Data Inh: cap Rep const
-- statement:
--   The Is Data Inh construction uses the cap Rep const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L31-L49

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

theorem CompanionTheory.D.Inhab.IsDataInh.capRep_const (k r m : ℕ) (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (w v : ℂ) :
    capRep k r (π0 k r) Bs w v = (∏ j : Fin m, (w - ((j : ℕ) : ℂ))) • v := by sorry
