-- Prove2me | Theorems.hex_96.hex_ce.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_bt
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.up_bt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:28:48.199264+00:00
-- url     : https://prove2.me/theorems/96ce3685-f4f2-42c9-8bd6-e59e93c99096
-- title:
--   Stabilizer Index Volumes: up bt
-- statement:
--   The Stabilizer Index Volumes construction uses the up bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L40-L42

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

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.up_bt {U : Matrix (Fin N) (Fin N) K} (h : Formalism.MainNotions.S.IsUpUni U) : U.BlockTriangular id := by sorry
