-- Prove2me | Theorems.hex_68.hex_69.Thm_Formalism_L2_G_Pend_norm_tw
-- name    : Formalism.L2.G.Pend.norm_tw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:18:07.30865+00:00
-- url     : https://prove2.me/theorems/6869007a-65b9-5a16-be34-a326bbfc5bea
-- title:
--   Pend: norm tw
-- statement:
--   The Pend construction uses the norm tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L505-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L505-L514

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
variable [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    (be : MvPowerSeries (Fin 2) (_root_.Formalism.L2.G.Pend.K0 p))
    (Th0 : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])

theorem Formalism.L2.G.Pend.norm_tw (v : X.Pl) (s : Fin (X.G.P.n' v)) {x : X.G.P.Qq v} (hx : x ≠ 0) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    ‖tw X ℂ_[p] v s x‖ = ‖(p : ℂ_[p])‖ ^ ordP (X.G.P.W v) p x := by sorry
