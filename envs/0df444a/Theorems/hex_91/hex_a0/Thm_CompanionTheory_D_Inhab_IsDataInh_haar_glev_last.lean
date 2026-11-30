-- Prove2me | Theorems.hex_91.hex_a0.Thm_CompanionTheory_D_Inhab_IsDataInh_haar_glev_last
-- name    : CompanionTheory.D.Inhab.IsDataInh.haar_glev_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:32:20.715984+00:00
-- url     : https://prove2.me/theorems/91a0cf68-ec18-5ccf-a217-00f4773a9da5
-- title:
--   Is Data Inh: haar glev last
-- statement:
--   The Is Data Inh construction uses the haar glev last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L105-L107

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

theorem CompanionTheory.D.Inhab.IsDataInh.haar_glev_last (k r : ℕ) : ∃ μ : Measure (Mt k r), B.IsHaarOn (Glev k r (Fin.last r)) μ := by sorry
