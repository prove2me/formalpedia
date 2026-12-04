-- Prove2me | Theorems.hex_70.hex_c5.Thm_Formalism_L2_G_Pend_delF_core
-- name    : Formalism.L2.G.Pend.delF_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:16:50.985054+00:00
-- url     : https://prove2.me/theorems/70c50e34-c5fb-58cf-a333-4a4e1d37c76d
-- title:
--   Pend: del F core
-- statement:
--   The Pend construction uses the del F core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L649-L671
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L649-L671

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

theorem Formalism.L2.G.Pend.delF_core (G G' : (X.Pj j).Xsp) (c0 : Kc)
    (hS : subD X Kc j G' = cD X Kc j c0 * lamB X Kc j (fun v => (B v)⁻¹) (subD X Kc j G))
    (hG : GoodG X Kc j G) (f : MvPowerSeries (X.ZA j) Kc) :
    GoodG X Kc j G' ∧ delF X Kc j G' (SA X Kc j B f) =
      (c0 * d1 X Kc j B * (n1 X Kc j B)⁻¹) • delF X Kc j G f := by sorry
