-- Prove2me | Theorems.hex_4d.hex_2d.Thm_Formalism_L2_G_Pend_thGeo_rep
-- name    : Formalism.L2.G.Pend.thGeo_rep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:57:33.196311+00:00
-- url     : https://prove2.me/theorems/4d2d0ce3-2207-532d-bcae-69f294dcde95
-- title:
--   Pend: th Geo rep
-- statement:
--   The Pend construction uses the th Geo rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L343-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L343-L354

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
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)

theorem Formalism.L2.G.Pend.thGeo_rep (hS : StabGeo X Kc hfin ThR) (j : ℕ) (c : X.Lv.comp j) (L0 : (X.Pj j).Tup) (La' : X.Lt (j + 1))
    (h0 : (c, L0) ∈ repOf X.Lv hfin j) : thGeo X Kc hfin ThR j (c, L0) La' = ThR j (c, L0) La' := by sorry
