-- Prove2me | Theorems.hex_aa.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_eval_mConeMap_951f610d8365
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_eval_mConeMap_951f610d8365
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:39:53.920562+00:00
-- url     : https://prove2.me/theorems/aa1b8592-8999-5074-a660-ebf1cfbd64c6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral eval m Cone Map 951f610d8365: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral eval m Cone Map 951f610d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral eval m Cone Map 951f610d8365 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral eval m Cone Map 951f610d8365 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegral.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegral.lean#L33-L40

import Mathlib
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_fa.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullSectionIntegral
import Theorems.hex_0d.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_eval_mConeMap_98a0bb99d678

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullSectionIntegral
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_eval_mConeMap_951f610d8365 (y : (Σ k, ι k) → Ω) (t : K → Ω) (f : MRing ι) :
    eval t (mConeMap y f) = aeval (fun p => t p.1 * y p) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullSectionIntegral».«eval_mConeMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_eval_mConeMap_951f610d8365
