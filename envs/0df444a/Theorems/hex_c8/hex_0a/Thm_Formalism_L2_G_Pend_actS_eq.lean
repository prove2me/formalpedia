-- Prove2me | Theorems.hex_c8.hex_0a.Thm_Formalism_L2_G_Pend_actS_eq
-- name    : Formalism.L2.G.Pend.actS_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:01.616496+00:00
-- url     : https://prove2.me/theorems/c80aacc4-4e53-53a3-9eb4-f9d61ec7f98b
-- title:
--   Pend: act S eq
-- statement:
--   The Pend construction uses the act S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L292-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L292-L299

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

theorem Formalism.L2.G.Pend.actS_eq (z : X.ZA j) : actS X Kc j B z =
    ∑ a', MvPowerSeries.C (cf X Kc j B z.1 z.2.1 z.2.2.1 a') * MvPowerSeries.X (⟨z.1, (z.2.1, a', z.2.2.2)⟩ : X.ZA j) := by sorry
