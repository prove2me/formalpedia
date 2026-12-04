-- Prove2me | Theorems.hex_ca.hex_0a.Thm_CrystallineSemistableComparison_CupAbs_om_cup
-- name    : CrystallineSemistableComparison.CupAbs.om_cup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:41:21.655273+00:00
-- url     : https://prove2.me/theorems/ca0a85f9-74a6-55f4-a5ee-953090f7cf93
-- title:
--   Cup Abs: om cup
-- statement:
--   The Cup Abs construction uses the om cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/OmCup.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/OmCup.lean#L17-L21

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
import Definitions.hex_1a.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_OmCup
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.CupAbs
variable {b b' : Base} {L : b.Fun} {L' : b'.Fun} {σ : b.R →+* b'.R} (m : GlobalTheory.LogCris.Mor L L' σ) {Λ Λ' : Type}
  [CommRing Λ] [CommRing Λ'] {c : Λ →+* b.R} {c' : Λ' →+* b'.R} (σ₀ : Λ →+* Λ') (h : ∀ a, σ (c a) = c' (σ₀ a))

theorem CrystallineSemistableComparison.CupAbs.om_cup {p q n : ℕ} (e : p + q = n) (x : CH.H (B.OM L c) p) (y : CH.H (B.OM L c) q) :
    (B.omMor m σ₀ h).pull n ((CH.mulP (B.OA L c)).cup e x y) =
      (CH.mulP (B.OA L' c')).cup e ((B.omMor m σ₀ h).pull p x) ((B.omMor m σ₀ h).pull q y) := by sorry
