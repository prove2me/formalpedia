-- Prove2me | Theorems.hex_c6.hex_9e.Thm_Formalism_L2_G_Pend_gamAt_ord
-- name    : Formalism.L2.G.Pend.gamAt_ord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:49.831722+00:00
-- url     : https://prove2.me/theorems/c69e4846-094e-5969-ac78-5f569cf13ecd
-- title:
--   Pend: gam At ord
-- statement:
--   The Pend construction uses the gam At ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L53-L57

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

theorem Formalism.L2.G.Pend.gamAt_ord (j : ℕ) (c : X.Lv.comp j) (γ : (X.Lv.lev j c).Γ) (v : X.Pl) :
    ordP (X.G.P.W v) p (gamAt X j c γ v : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)).det =
      ordP ((X.Pj j).W (X.vJ j v)) p ((X.Lv.lev j c).act (X.vJ j v) γ :
        Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq (X.vJ j v))).det := by sorry
