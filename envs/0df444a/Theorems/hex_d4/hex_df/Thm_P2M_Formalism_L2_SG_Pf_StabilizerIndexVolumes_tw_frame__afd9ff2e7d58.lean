-- Prove2me | Theorems.hex_d4.hex_df.Thm_P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_frame__afd9ff2e7d58
-- name    : P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_frame__afd9ff2e7d58
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:27:42.329571+00:00
-- url     : https://prove2.me/theorems/d4df77ca-15f5-5537-88cd-571e0234f972
-- title:
--   P2 M Formalism L2 SG Pf Stabilizer Index Volumes tw frame  afd9ff2e7d58: P2 M Formalism L2 SG Pf Stabilizer Index Volumes tw frame  afd9ff2e7d58
-- statement:
--   The P2 M Formalism L2 SG Pf Stabilizer Index Volumes tw frame  afd9ff2e7d58 construction uses the P2 M Formalism L2 SG Pf Stabilizer Index Volumes tw frame  afd9ff2e7d58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L106-L109

import Mathlib
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
  {F : Formalism.MainNotions.S.FlagG S r T} {F' : Formalism.MainNotions.S.FlagG S r T'} {L : Matrix (Fin (r + 1)) (Fin (r + 1)) E}

theorem P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_frame__afd9ff2e7d58 (hL : IsUnit L.det) (hZ : IsUnit (Formalism.MainNotions.S.Zhat F F').det) (hG : IsUnit (gramOf (gg F F')).det)
    (β : Matrix.GeneralLinearGroup (Fin (r + 1)) E) (b : Fin (r + 1)) :
    tw F F' L hL hZ hG β (F'.fvec b) = ∑ c, P'm F F' L (β : Matrix (Fin (r + 1)) (Fin (r + 1)) E) c b • F'.fvec c := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabilizerIndexVolumes».«tw_frame'» := P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_frame__afd9ff2e7d58
