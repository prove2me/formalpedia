-- Prove2me | Theorems.hex_85.hex_33.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_chartRingZ_of_isRep_abafe821890f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_chartRingZ_of_isRep_abafe821890f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:36.696282+00:00
-- url     : https://prove2.me/theorems/85338cf1-ec9b-4033-9eee-21c01bd9d10d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section mem chart Ring Z of is Rep abafe821890f: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section mem chart Ring
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section mem chart Ring Z of is Rep abafe821890f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section mem chart Ring Z of is Rep abafe821890f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L156-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L156-L171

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_chartRingZ_of_isRep_abafe821890f {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {T : Submonoid (MRing ι)}
    {x : LocalizedModule T (MRing ι ⧸ idealOver y ℤ)} {t : Ω} {a : K → ℤ}
    (ht : IsRep y ℤ T x c t a) : t * ∏ k, y ⟨k, c k⟩ ^ (-a k) ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«mem_chartRingZ_of_isRep» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_chartRingZ_of_isRep_abafe821890f
