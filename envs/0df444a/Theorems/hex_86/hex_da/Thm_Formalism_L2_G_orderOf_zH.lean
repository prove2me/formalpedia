-- Prove2me | Theorems.hex_86.hex_da.Thm_Formalism_L2_G_orderOf_zH
-- name    : Formalism.L2.G.orderOf_zH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:07:19.254424+00:00
-- url     : https://prove2.me/theorems/86da8d45-8f1d-4ad2-9a18-13c651c01855
-- title:
--   G: order Of z H
-- statement:
--   The G construction uses the order Of z H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L59-L62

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

theorem Formalism.L2.G.orderOf_zH (φ : Formalism.HC.Frame) (h : φ.A) : orderOf (zH φ h) = addOrderOf h := by sorry
