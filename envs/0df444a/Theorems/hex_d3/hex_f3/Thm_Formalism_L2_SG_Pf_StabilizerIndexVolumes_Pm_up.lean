-- Prove2me | Theorems.hex_d3.hex_f3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_Pm_up
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.Pm_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:24:05.316187+00:00
-- url     : https://prove2.me/theorems/d3f35408-f495-5a03-b851-32f745a9d17b
-- title:
--   Stabilizer Index Volumes: Pm up
-- statement:
--   The Stabilizer Index Volumes construction uses the Pm up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L82-L84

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

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.Pm_up (hLl : Formalism.MainNotions.S.IsLoUni L) {β : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (hβ : Formalism.MainNotions.S.IsLoUni β) :
    Formalism.MainNotions.S.IsUpUni (Pm L β) := by sorry
