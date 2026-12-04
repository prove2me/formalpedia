-- Prove2me | Theorems.hex_b2.hex_18.Thm_Formalism_L2_G_Pend_invariance_representatives_trivial
-- name    : Formalism.L2.G.Pend.invariance_representatives_trivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:25.123006+00:00
-- url     : https://prove2.me/theorems/b218f0aa-1e85-5774-ac06-e83de5906c92
-- title:
--   Pend: invariance representatives trivial
-- statement:
--   The Pend construction uses the invariance representatives trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L458-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L458-L467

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

theorem Formalism.L2.G.Pend.invariance_representatives_trivial (D : Formalism.BasicNotions.D7) (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])
    {Gd : ∀ j, (X.Pj j).Xsp → Prop} (hT : ∀ j c, (X.Lv.lev j c).TrivStab) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    DelEquivOn X ℂ_[p] Gd → VtIn X Gd → Formalism.MainNotions.FormalGroupSystem.MinkowskiCounting D X (pendR X E hfin hst be ThR) := by sorry
