-- Prove2me | Theorems.hex_63.hex_bc.Thm_Formalism_L2_G_Pend_eSX_smul
-- name    : Formalism.L2.G.Pend.eSX_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:03:06.086399+00:00
-- url     : https://prove2.me/theorems/63bcf29a-d604-5a38-98ba-0c7e74ec3911
-- title:
--   Pend: e SX smul
-- statement:
--   The Pend construction uses the e SX smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L220-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L220-L228

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.eSX_smul (hpK : (p : X.G.Kf) ≠ 0) (j : ℕ) (c : X.Lv.comp j) (γ : (X.Lv.lev j c).Γ) (L : (X.Pj j).Tup)
    (hL : (X.Pj j).IsLatTup L) :
    eSX X j (c, (X.Lv.lev j c).smul γ L) = eSX X j (c, L) * pP X X.G.Kf j (gamAt X j c γ) := by sorry
