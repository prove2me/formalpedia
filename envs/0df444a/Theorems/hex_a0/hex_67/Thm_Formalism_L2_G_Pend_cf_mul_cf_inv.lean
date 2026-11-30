-- Prove2me | Theorems.hex_a0.hex_67.Thm_Formalism_L2_G_Pend_cf_mul_cf_inv
-- name    : Formalism.L2.G.Pend.cf_mul_cf_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:50:49.131999+00:00
-- url     : https://prove2.me/theorems/a067b1f9-ce95-520d-9cf6-8e1f1ab29ee6
-- title:
--   Pend: cf mul cf inv
-- statement:
--   The Pend construction uses the cf mul cf inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L524-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L524-L532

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))

theorem Formalism.L2.G.Pend.cf_mul_cf_inv (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    cf X Kc j B v s * cf X Kc j (fun v => (B v)⁻¹) v s = 1 := by sorry
