-- Prove2me | Theorems.hex_a0.hex_2f.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_cOf_smul
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.cOf_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:39:51.69518+00:00
-- url     : https://prove2.me/theorems/a02f128d-690e-5d80-9d16-0ab4d364a081
-- title:
--   Stabilizer Index Volumes: c Of smul
-- statement:
--   The Stabilizer Index Volumes construction uses the c Of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean#L26-L27

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_8c.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SESymmApply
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.cOf_smul (g : ι → S.V) (a : E) (v : S.V) : cOf g (a • v) = a • cOf g v := by sorry
