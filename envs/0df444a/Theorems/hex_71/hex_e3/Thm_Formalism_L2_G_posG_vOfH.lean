-- Prove2me | Theorems.hex_71.hex_e3.Thm_Formalism_L2_G_posG_vOfH
-- name    : Formalism.L2.G.posG_vOfH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:13:53.063827+00:00
-- url     : https://prove2.me/theorems/71e362be-2e62-46aa-9400-40b78e7d51b4
-- title:
--   G: pos G v Of H
-- statement:
--   The G construction uses the pos G v Of H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L127-L129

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

theorem Formalism.L2.G.posG_vOfH (φ : Formalism.HC.Frame) (h t : φ.A) (s : Fin (orderOf (zH φ h))) :
    posG (zH φ h) ⟨vOfH φ h t, s⟩ = tau1P φ (bsH φ h t + s.val • h) := by sorry
