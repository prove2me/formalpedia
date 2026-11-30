-- Prove2me | Theorems.hex_4c.hex_0d.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_mul
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.up_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:01:55.67323+00:00
-- url     : https://prove2.me/theorems/4c0db3e4-2bab-470f-b4a6-60b2e7a5faa4
-- title:
--   Stabilizer Index Volumes: up mul
-- statement:
--   The Stabilizer Index Volumes construction uses the up mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L71-L74

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {K : Type*} [Field K] {N : ℕ}

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.up_mul {A B : Matrix (Fin N) (Fin N) K} (hA : Formalism.MainNotions.S.IsUpUni A) (hB : Formalism.MainNotions.S.IsUpUni B) :
    Formalism.MainNotions.S.IsUpUni (A * B) := by sorry
