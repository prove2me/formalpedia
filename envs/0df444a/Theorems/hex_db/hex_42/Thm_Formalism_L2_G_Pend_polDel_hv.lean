-- Prove2me | Theorems.hex_db.hex_42.Thm_Formalism_L2_G_Pend_polDel_hv
-- name    : Formalism.L2.G.Pend.polDel_hv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:51:05.756285+00:00
-- url     : https://prove2.me/theorems/db42d0a2-825d-49c1-873d-64e18d0ba927
-- title:
--   Pend: pol Del hv
-- statement:
--   The Pend construction uses the pol Del hv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L242-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L242-L257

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

theorem Formalism.L2.G.Pend.polDel_hv (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (Ge : ∀ v : X.Pl, Fin (X.G.P.n' v) → (X.Pj j).Xsp)
    (hh : ∀ v s, IsOddPos s → ∀ k, h v s k ≤ NN X.G.P.m X.t j)
    (hc : ∀ v s, IsOddPos s → (c v s : ℤ) = cMu X j v s)
    (hs : ∀ v s, IsOddPos s → ((∑ k, h v s k : ℕ) : ℤ) = szMu X j v s) :
    polDel X Kc j (∏ v, ∏ s, if IsOddPos s then hvOdd X j v s (x v s) (c v s) (h v s) else Ge v s) =
      ∏ v, ∏ s, if IsOddPos s then hvOdd' X Kc j v s (x v s) (c v s) (h v s)
        else subD X Kc j (Ge v s) * (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat := by sorry
