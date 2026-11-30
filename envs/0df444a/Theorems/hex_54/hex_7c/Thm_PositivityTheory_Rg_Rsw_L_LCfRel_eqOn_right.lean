-- Prove2me | Theorems.hex_54.hex_7c.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_eqOn_right
-- name    : PositivityTheory.Rg.Rsw.L.LCfRel.eqOn_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:19.278117+00:00
-- url     : https://prove2.me/theorems/547c67da-2a58-440d-98b9-9ccb86005744
-- title:
--   LCf Rel: eq On right
-- statement:
--   The LCf Rel construction uses the eq On right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L84-L93

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel

theorem PositivityTheory.Rg.Rsw.L.LCfRel.eqOn_right {U : Set ℂ} (hUo : IsOpen U) (hU : ∃ τ : ℝ, {z : ℂ | τ < z.re} ⊆ U) (hpc : IsPreconnected U)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (hg : DifferentiableOn ℂ g U) (σ : ℝ)
    (e : ∀ z : ℂ, σ < z.re → h z = g z) : Set.EqOn h g U := by sorry
