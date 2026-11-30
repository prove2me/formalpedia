-- Prove2me | Theorems.hex_a2.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_cellMon_aeval_ne_c1a4f34e8039
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_cellMon_aeval_ne_c1a4f34e8039
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:29.982904+00:00
-- url     : https://prove2.me/theorems/a2be28ce-9844-5794-b031-6c2e40223ee6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section cell Mon aeval ne c1a4f34e8039: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section cell Mon aeval ne c1a4f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section cell Mon aeval ne c1a4f34e8039 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section cell Mon aeval ne c1a4f34e8039 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L124-L132

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_cellMon_aeval_ne_c1a4f34e8039 {I : ∀ k, Finset (ι k)} (hI : ∀ k, ∀ i ∈ I k, y ⟨k, i⟩ ≠ 0) {t : MRing ι}
    (ht : t ∈ KH.cellMon ℤ I) : aeval y t ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«cellMon_aeval_ne» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_cellMon_aeval_ne_c1a4f34e8039
