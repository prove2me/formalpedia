-- Prove2me | Theorems.hex_61.hex_00.Thm_Formalism_L2_G_Pend_ker_law
-- name    : Formalism.L2.G.Pend.ker_law
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:35.816543+00:00
-- url     : https://prove2.me/theorems/610082a0-9168-57a0-b489-4b369ea835bb
-- title:
--   Pend: ker law
-- statement:
--   The Pend construction uses the ker law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesLaw.lean#L71-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesLaw.lean#L71-L98

import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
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

theorem Formalism.L2.G.Pend.ker_law (hp0 : (p : Kc) ≠ 0) {Gd : ∀ j, (X.Pj j).Xsp → Prop} (hD : DelEquivOn X Kc Gd)
    (Th : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc) (hK : KapLaw X Kc Th) (j : ℕ)
    (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1)) (γ : (X.Lv.lev j c).Γ) (G : (X.Pj j).Xsp)
    (hL : (X.Pj j).IsLatTup L) (hGood : Gd j G) (t : X.G.Kf) :
    (eSX X j (c, (X.Lv.lev j c).smul γ L) * t) •
        delF X Kc j ((((X.Lv.lev j c).χ γ : X.G.Oˣ) : X.G.O) • (X.Lv.lev j c).actX γ G)
          (Th j (c, (X.Lv.lev j c).smul γ L) La') =
      (eSX X j (c, L) * t) • delF X Kc j G (Th j (c, L) La') := by sorry
