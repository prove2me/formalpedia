-- Prove2me | Theorems.hex_84.hex_5c.Thm_CrystallineSemistableComparison_IterG_omMor_pull_indep
-- name    : CrystallineSemistableComparison.IterG.omMor_pull_indep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:01:06.400781+00:00
-- url     : https://prove2.me/theorems/845cdfd9-36e9-57b9-9675-f322eb8830c7
-- title:
--   Iter G: om Mor pull indep
-- statement:
--   The Iter G construction uses the om Mor pull indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/OmMorPullIndep.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/OmMorPullIndep.lean#L12-L17

import Mathlib
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_de.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_OmMorPullIndep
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.IterG

theorem CrystallineSemistableComparison.IterG.omMor_pull_indep {b b' : Base} {L : b.Fun} {L' : b'.Fun} {σ : b.R →+* b'.R} (mm : GlobalTheory.LogCris.Mor L L' σ)
    {Λ : Type} [CommRing Λ] {c : Λ →+* b.R} {c' : Λ →+* b'.R} (σ₀ σ₁ : Λ →+* Λ) (h₀ : ∀ a, σ (c a) = c' (σ₀ a))
    (h₁ : ∀ a, σ (c a) = c' (σ₁ a)) (j : ℕ) (x : CH.H (B.OM L c) j) :
    (B.omMor (c := c) (c' := c') mm σ₀ h₀).pull j x = (B.omMor (c := c) (c' := c') mm σ₁ h₁).pull j x := by sorry
