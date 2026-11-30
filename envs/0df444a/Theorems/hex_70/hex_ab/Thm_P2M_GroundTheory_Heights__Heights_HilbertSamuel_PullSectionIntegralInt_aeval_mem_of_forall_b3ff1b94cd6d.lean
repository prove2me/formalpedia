-- Prove2me | Theorems.hex_70.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegralInt_aeval_mem_of_forall_b3ff1b94cd6d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegralInt_aeval_mem_of_forall_b3ff1b94cd6d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:20.300551+00:00
-- url     : https://prove2.me/theorems/70abb362-f8c7-5b50-ba94-39e868c1a898
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral Int aeval mem of forall b3ff1b94cd6d: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral Int aeval mem of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral Int aeval mem of forall b3ff1b94cd6d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral Int aeval mem of forall b3ff1b94cd6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegralInt.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegralInt.lean#L15-L20

import Mathlib
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_02.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegralInt
import Definitions.hex_fa.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullSectionIntegral
import Definitions.hex_66.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullSectionIntegralInt
import Theorems.hex_24.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_aeval_mem_of_forall_77b48c7fe820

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullSectionIntegralInt

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegralInt_aeval_mem_of_forall_b3ff1b94cd6d {σ Ω : Type} [Field Ω] (V : Subring Ω) (y' : σ → Ω) (hy : ∀ p, y' p ∈ V)
    (b : MvPolynomial σ ℤ) : aeval y' b ∈ V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullSectionIntegralInt».«aeval_mem_of_forall» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegralInt_aeval_mem_of_forall_b3ff1b94cd6d
