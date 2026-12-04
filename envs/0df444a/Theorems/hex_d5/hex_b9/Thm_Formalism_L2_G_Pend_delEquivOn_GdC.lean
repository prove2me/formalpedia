-- Prove2me | Theorems.hex_d5.hex_b9.Thm_Formalism_L2_G_Pend_delEquivOn_GdC
-- name    : Formalism.L2.G.Pend.delEquivOn_GdC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:33:10.36515+00:00
-- url     : https://prove2.me/theorems/d5b943d0-639d-535d-9223-2d922cac2df6
-- title:
--   Pend: del Equiv On Gd C
-- statement:
--   The Pend construction uses the del Equiv On Gd C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceIffAdditiveMapsExist.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceIffAdditiveMapsExist.lean#L41-L43

import Definitions.hex_ee.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SysC
import Definitions.hex_22.hex_dc.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCoefficients
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.G.Pend.delEquivOn_GdC (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] :
    DelEquivOn X Kc (GdC X Kc) := by sorry
