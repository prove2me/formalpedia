-- Prove2me | Theorems.hex_59.hex_c9.Thm_Formalism_L2_G_Pend_delF_equiv
-- name    : Formalism.L2.G.Pend.delF_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:38.955767+00:00
-- url     : https://prove2.me/theorems/59c9223d-511c-58d0-8cb6-03fdd6b43168
-- title:
--   Pend: del F equiv
-- statement:
--   The Pend construction uses the del F equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L809-L813
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L809-L813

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

theorem Formalism.L2.G.Pend.delF_equiv (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v)) (G : (X.Pj j).Xsp)
    (f : MvPowerSeries (X.ZA j) Kc) (hG : GoodG X Kc j G) (hO : OddDeg X j G) :
    GoodG X Kc j ((X.Pj j).natAct A G) ∧
      delF X Kc j ((X.Pj j).natAct A G) (SA X Kc j (glAt X j A) f) = cB X Kc j A • delF X Kc j G f := by sorry
