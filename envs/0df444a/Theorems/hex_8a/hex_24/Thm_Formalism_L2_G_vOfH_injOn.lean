-- Prove2me | Theorems.hex_8a.hex_24.Thm_Formalism_L2_G_vOfH_injOn
-- name    : Formalism.L2.G.vOfH_injOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:31.88646+00:00
-- url     : https://prove2.me/theorems/8a241768-d284-5ec5-a578-14368e33aa35
-- title:
--   G: v Of H inj On
-- statement:
--   The G construction uses the v Of H inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L121-L125

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G

theorem Formalism.L2.G.vOfH_injOn (φ : Formalism.HC.Frame) (h : φ.A) : Set.InjOn (vOfH φ h) (Set.range (bsH φ h)) := by sorry
