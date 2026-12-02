-- Prove2me | Theorems.hex_7e.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_eq_of_isRep_f97263fd6052
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_eq_of_isRep_f97263fd6052
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:13:45.92123+00:00
-- url     : https://prove2.me/theorems/7e98164a-2845-534d-82b7-5ac4c15c9b3e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section val eq of is Rep f97263fd6052: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section val eq of is Rep f97263fd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section val eq of is Rep f97263fd6052 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section val eq of is Rep f97263fd6052 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L242-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L242-L261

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_eq_of_isRep_f97263fd6052 {I : ∀ k, Finset (ι k)} (hI : ∀ k, ∀ i ∈ I k, y ⟨k, i⟩ ≠ 0)
    {x : LocalizedModule (KH.cellMon ℤ I) (MRing ι ⧸ idealOver y ℤ)} {c c' : ∀ k, ι k} {s s' : Ω} {a : K → ℤ}
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hc' : ∀ k, y ⟨k, c' k⟩ ≠ 0)
    (hx : IsRep y ℤ (KH.cellMon ℤ I) x c s a) (hx' : IsRep y ℤ (KH.cellMon ℤ I) x c' s' a) : s = s' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«val_eq_of_isRep» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_eq_of_isRep_f97263fd6052
