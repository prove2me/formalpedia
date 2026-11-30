-- Prove2me | Theorems.hex_c8.hex_86.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_indicator_band_eventually_6a6cc7f042d6
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_indicator_band_eventually_6a6cc7f042d6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:12:01.705124+00:00
-- url     : https://prove2.me/theorems/c88689f9-0f62-522d-a6e7-6f5ad28b1a09
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit indicator band eventually 6a6cc7f042d6: P2 M Ground Theory Heights  Heights Analytic Limit indicator band eventually 6a6cc7f042d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit indicator band eventually 6a6cc7f042d6 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit indicator band eventually 6a6cc7f042d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETruncMass.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETruncMass.lean#L13-L34

import Mathlib
import Definitions.hex_bb.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncMass
import Definitions.hex_ee.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOfTendstoOfIntegralLe
import Definitions.hex_5f.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh locDens mInt MIntegrable integralWith)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_indicator_band_eventually_6a6cc7f042d6 {X : Type} (Yo : Set X) (r : X → ℝ) (R₀ : ℝ) (O : ℝ → Set X)
    (hO : ∀ R x, x ∈ O R ↔ x ∈ Yo ∧ r x < R) (x : X) :
    ∀ᶠ n : ℕ in atTop, (O (R₀ + n) \ O R₀).indicator (1 : X → ℝ) x = (tail Yo r R₀).indicator 1 x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«indicator_band_eventually» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_indicator_band_eventually_6a6cc7f042d6
