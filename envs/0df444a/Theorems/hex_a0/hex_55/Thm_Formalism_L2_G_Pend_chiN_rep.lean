-- Prove2me | Theorems.hex_a0.hex_55.Thm_Formalism_L2_G_Pend_chiN_rep
-- name    : Formalism.L2.G.Pend.chiN_rep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:55.652894+00:00
-- url     : https://prove2.me/theorems/a05560d0-b3bc-5e61-9466-1afc3795a7bc
-- title:
--   Pend: chi N rep
-- statement:
--   The Pend construction uses the chi N rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L162-L169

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
variable (hp0 : (p : Kc) ≠ 0)
include hp0
omit hp0
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)

theorem Formalism.L2.G.Pend.chiN_rep (hK : KapStab X Kc) (j : ℕ) (c : X.Lv.comp j) (L0 : (X.Pj j).Tup)
    (h0 : (c, L0) ∈ repOf X.Lv hfin j) : chiN X Kc hfin j (c, L0) = 1 := by sorry
