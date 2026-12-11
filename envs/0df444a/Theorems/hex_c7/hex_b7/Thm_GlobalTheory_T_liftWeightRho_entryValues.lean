-- Prove2me | Theorems.hex_c7.hex_b7.Thm_GlobalTheory_T_liftWeightRho_entryValues
-- name    : GlobalTheory.T.liftWeightRho_entryValues
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:11:55.484299+00:00
-- url     : https://prove2.me/theorems/c7b76849-b103-5285-9665-2ed2a8f14926
-- title:
--   T: lift Weight Rho entry Values
-- statement:
--   The T construction uses the lift Weight Rho entry Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftWeightRhoEntryValuesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftWeightRhoEntryValuesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ad.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntryValues
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightCombinatorialDataULeUZero
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntryValuesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.ExpTie GlobalTheory.ExpTie.Lift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.liftWeightRho_entryValues : ∀ {D : Formalism.BasicNotions.D7} (L : Formalism.BasicNotions.SizeData₂ D) (j : Fin D.R.m) (τ : D.what₂.Tau), Formalism.IndefR.Bridge.IsLamPrime (GlobalTheory.ExpTie.Lift.lamL j τ) ((j : ℕ) + 1) τ → GlobalTheory.ExpTie.Lift.ValsAt L j τ := by sorry
