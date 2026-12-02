-- Prove2me | Theorems.hex_98.hex_b4.Thm_Formalism_L2_G_Pend_ap_sum_right
-- name    : Formalism.L2.G.Pend.ap_sum_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:43.587363+00:00
-- url     : https://prove2.me/theorems/98b40906-0e2e-55f7-a698-31c1393f27e6
-- title:
--   Pend: ap sum right
-- statement:
--   The Pend construction uses the ap sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L63-L69

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]

theorem Formalism.L2.G.Pend.ap_sum_right {ι : Type} (s : Finset ι) (c : ι → S) (P : MvPolynomial σ S) (F : ι → MvPolynomial σ S) :
    ap P (∑ i ∈ s, C (c i) * F i) = ∑ i ∈ s, c i * ap P (F i) := by sorry
