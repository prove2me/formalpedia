-- Prove2me | Theorems.hex_6c.hex_14.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_bt
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.lo_bt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:29:26.540846+00:00
-- url     : https://prove2.me/theorems/6c14551f-9e4f-4523-9c00-bef2a6a487ce
-- title:
--   Stabilizer Index Volumes: lo bt
-- statement:
--   The Stabilizer Index Volumes construction uses the lo bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L35-L38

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

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.lo_bt {L : Matrix (Fin N) (Fin N) K} (h : Formalism.MainNotions.S.IsLoUni L) :
    L.BlockTriangular OrderDual.toDual := by sorry
