-- Prove2me | Theorems.hex_8d.hex_55.Thm_GlobalTheory_SnMass_VolN_LeftMul_pos_wI
-- name    : GlobalTheory.SnMass.VolN.LeftMul.pos_wI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:01:10.245474+00:00
-- url     : https://prove2.me/theorems/8d55b31d-e1a8-569e-95a6-335921d56bcd
-- title:
--   Left Mul: pos w I
-- statement:
--   The Left Mul construction uses the pos w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentBlockEntriesMulOfHasFlagDepthAtLeast.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentBlockEntriesMulOfHasFlagDepthAtLeast.lean#L14-L18

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentBlockEntriesMulOfHasFlagDepthAtLeast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.LeftMul

theorem GlobalTheory.SnMass.VolN.LeftMul.pos_wI (k r : ℕ) (j : Fin (k + 1)) : pos k r (wI k r j) = r := by sorry
