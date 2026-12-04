-- Prove2me | Theorems.hex_ba.hex_d7.Thm_Formalism_L2_G_Pend_ySub_tau
-- name    : Formalism.L2.G.Pend.ySub_tau
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:49:41.449703+00:00
-- url     : https://prove2.me/theorems/bad76433-1c5d-5c07-b8d6-849e1d50d73b
-- title:
--   Pend: y Sub tau
-- statement:
--   The Pend construction uses the y Sub tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L673-L698
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L673-L698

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

theorem Formalism.L2.G.Pend.ySub_tau (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    ((mAt X Kc j v s ((B v)⁻¹ : GL _ _)).map (cD X Kc j)) * ySub X Kc j v s =
      cD X Kc j (if IsOddPos s then (ec X Kc j B v s)⁻¹ else 1) •
        (ySub X Kc j v s).map (lamB X Kc j fun v => (B v)⁻¹) := by sorry
