-- Prove2me | Theorems.hex_d1.hex_08.Thm_Formalism_L2_G_Pend_delF_hv_nu
-- name    : Formalism.L2.G.Pend.delF_hv_nu
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:33:43.188208+00:00
-- url     : https://prove2.me/theorems/d10818ae-9287-53d6-ada9-9e583dce4c47
-- title:
--   Pend: del F hv nu
-- statement:
--   The Pend construction uses the del F hv nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L463-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L463-L473

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.delF_hv_nu (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (hh : ∀ v s k, h v s k ≤ NN X.G.P.m X.t j) (f : MvPowerSeries (X.ZA j) Kc) :
    delF X Kc j (∏ v, ∏ s, if IsOddPos s
        then hvOdd X j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven X j v s (x v s) (c v s) (h v s) (hh v s)) f =
      pairD X Kc j (∏ v, ∏ s, if IsOddPos s
        then hvOdd' X Kc j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven' X Kc j v s (x v s) (c v s) (h v s) (hh v s) *
          (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat) f := by sorry
