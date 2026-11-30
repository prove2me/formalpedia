-- Prove2me | Theorems.hex_59.hex_68.Thm_Formalism_MainNotions_Inhab_bsC_idem
-- name    : Formalism.MainNotions.Inhab.bsC_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:47.278442+00:00
-- url     : https://prove2.me/theorems/5968047d-cc46-559a-90ac-c7b9320a8fb9
-- title:
--   Inhab: bs C idem
-- statement:
--   The Inhab construction uses the bs C idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLatInst.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLatInst.lean#L19-L21

import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.BasicNotions.Examples₂
variable {N : ℕ} [NeZero N]

theorem Formalism.MainNotions.Inhab.bsC_idem (h t : ZMod N) : bsC h (bsC h t) = bsC h t := by sorry
