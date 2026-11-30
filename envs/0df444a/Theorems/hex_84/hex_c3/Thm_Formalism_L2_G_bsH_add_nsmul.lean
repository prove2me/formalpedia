-- Prove2me | Theorems.hex_84.hex_c3.Thm_Formalism_L2_G_bsH_add_nsmul
-- name    : Formalism.L2.G.bsH_add_nsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:27:20.774772+00:00
-- url     : https://prove2.me/theorems/84c3722f-c23d-5507-a316-b669f6e8a47e
-- title:
--   G: bs H add nsmul
-- statement:
--   The G construction uses the bs H add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L102-L104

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

theorem Formalism.L2.G.bsH_add_nsmul (φ : Formalism.HC.Frame) (h t : φ.A) (i : ℕ) : bsH φ h (t + i • h) = bsH φ h t := by sorry
