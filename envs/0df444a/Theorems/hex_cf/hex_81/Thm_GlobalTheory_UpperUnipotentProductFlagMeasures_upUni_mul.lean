-- Prove2me | Theorems.hex_cf.hex_81.Thm_GlobalTheory_UpperUnipotentProductFlagMeasures_upUni_mul
-- name    : GlobalTheory.UpperUnipotentProductFlagMeasures.upUni_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:35.709499+00:00
-- url     : https://prove2.me/theorems/cf815667-e854-5a0e-a25b-645c9573970a
-- title:
--   Upper Unipotent Product Flag Measures: up Uni mul
-- statement:
--   The Upper Unipotent Product Flag Measures construction uses the up Uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UpUniMul.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UpUniMul.lean#L10-L27

import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_58.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpUniMul
import Theorems.hex_60.hex_46.Thm_Formalism_FourierDecayAlt_P_K_upUni_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.UpperUnipotentProductFlagMeasures

theorem GlobalTheory.UpperUnipotentProductFlagMeasures.upUni_mul {R : Type u_1} [CommRing R] {n : ℕ} {l l' : Matrix (Fin n) (Fin n) R}
    (h : Formalism.MainNotions.S.IsUpUni l) (h' : Formalism.MainNotions.S.IsUpUni l') : Formalism.MainNotions.S.IsUpUni (l * l') := by sorry
