-- Prove2me | Theorems.hex_59.hex_35.Thm_Formalism_L2_G_Pend_lamB_YtMat
-- name    : Formalism.L2.G.Pend.lamB_YtMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:59:35.427058+00:00
-- url     : https://prove2.me/theorems/5935e2d6-079b-43e7-be4d-90fbb1ea42e5
-- title:
--   Pend: lam B Yt Mat
-- statement:
--   The Pend construction uses the lam B Yt Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L482-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L482-L494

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

theorem Formalism.L2.G.Pend.lamB_YtMat (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (YtMat X Kc j v s).map (lamB X Kc j B) = YtMat X Kc j v s * ((cf X Kc j B v s).map (cD X Kc j)) := by sorry
