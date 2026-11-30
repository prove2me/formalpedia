-- Prove2me | Theorems.hex_a0.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_mem_d7326a0a6703
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_mem_d7326a0a6703
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:27.500285+00:00
-- url     : https://prove2.me/theorems/a0c10a65-198c-5fbe-81cc-e32ee52c3a2e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic aeval mem d7326a0a6703: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic aeval mem d7326a0a6703
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic aeval mem d7326a0a6703 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic aeval mem d7326a0a6703 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFormsGeneric.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFormsGeneric.lean#L21-L26

import Mathlib
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_06.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullRatiosAlgebraic
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFormsGeneric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_mem_d7326a0a6703 (F : IntermediateField ℚ Ω) (w : (Σ k, ι k) → Ω) (hw : ∀ p, w p ∈ F) (f : MRing ι) :
    aeval w f ∈ F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFormsGeneric».«aeval_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_mem_d7326a0a6703
