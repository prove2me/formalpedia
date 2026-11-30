-- Prove2me | Theorems.hex_d0.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_cechD_45f26d5bbe96
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_cechD_45f26d5bbe96
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:20:05.611126+00:00
-- url     : https://prove2.me/theorems/d0813dee-66fb-5c7f-a4d5-4bcab13d56c8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Coch cech D 45f26d5bbe96: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Coch cech D 45f26d5bbe96
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Coch cech D 45f26d5bbe96 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Coch cech D 45f26d5bbe96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L394-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L394-L416

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)] (y : (Σ k, ι k) → Ω) (p : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_cechD_45f26d5bbe96 (n : ℕ) (w : KH.CechC ℤ ι (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ) n) :
    redCoch y p (n + 1) (KH.cechD ℤ ι _ n w) = KH.cechD (ZMod p) ι _ n (redCoch y p n w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«redCoch_cechD» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_cechD_45f26d5bbe96
