-- Prove2me | Theorems.hex_92.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_mono_6ec653e82c4f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_mono_6ec653e82c4f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:49.156133+00:00
-- url     : https://prove2.me/theorems/9299c7ed-37c0-5f2c-ab21-15ed25a85452
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded H mono 6ec653e82c4f: P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded H mono 6ec653e82c4f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded H mono 6ec653e82c4f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded H mono 6ec653e82c4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean#L35-L40

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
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
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_mono_6ec653e82c4f {P : Ideal (MRing ι)} {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {C C' : ℝ} {s : Ω}
    (h : IsBoundedH P y A τ C s) (hC : C ≤ C') : IsBoundedH P y A τ C' s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isBoundedH_mono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_mono_6ec653e82c4f
