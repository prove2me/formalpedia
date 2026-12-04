-- Prove2me | Theorems.hex_58.hex_6b.Thm_PositivityTheory_SiegelWeilFormula_Khead_strip
-- name    : PositivityTheory.SiegelWeilFormula.Khead.strip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:06:09.150396+00:00
-- url     : https://prove2.me/theorems/586b465b-28a0-5ce8-bf51-12d544581ec9
-- title:
--   Khead: strip
-- statement:
--   The Khead construction uses the strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/EisensteinMeromorphy/DiffContOfReg.lean#L56-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/EisensteinMeromorphy/DiffContOfReg.lean#L56-L169

import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_2b.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_DiffContOfReg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Set GlobalTheory.Cont GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Khead
variable {X : Type} [TopologicalSpace X] {h : X → ℝ}

theorem PositivityTheory.SiegelWeilFormula.Khead.strip (h1 : ∀ x, 1 ≤ h x) {g : ℂ → X → ℂ}
    (hp : ∀ s₀ : ℂ, ∃ (k : ℕ) (H : ℂ → X → ℂ), An.Reg h H s₀ ∧ ∀ᶠ s in 𝓝[≠] s₀, ∀ x, H s x = (s - s₀) ^ k * g s x)
    {t : ℝ} (hr : ∀ s : ℂ, t < s.re → An.Reg h g s) (s₀ : ℂ) :
    ∃ (U : Set ℂ) (p : Polynomial ℂ) (G : ℂ → X → ℂ), IsOpen U ∧ IsRightDomain U ∧ s₀ ∈ U ∧ p ≠ 0 ∧
      (∀ s ∈ U, An.Reg h G s) ∧ ∀ s : ℂ, t < s.re → ∀ x, G s x = p.eval s * g s x := by sorry
