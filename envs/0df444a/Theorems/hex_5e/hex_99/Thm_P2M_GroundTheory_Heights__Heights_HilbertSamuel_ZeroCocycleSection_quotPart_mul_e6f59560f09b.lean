-- Prove2me | Theorems.hex_5e.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_mul_e6f59560f09b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_mul_e6f59560f09b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:19.344813+00:00
-- url     : https://prove2.me/theorems/5e992c5b-7f73-547e-9b58-a8bdc623d96f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section quot Part mul e6f59560f09b: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section quot Part mul e6f59560f09b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section quot Part mul e6f59560f09b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section quot Part mul e6f59560f09b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L51-L63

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
variable {S : Type} [CommRing S] {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_mul_e6f59560f09b {c d : K → ℤ} {x y : MRingOver S ι ⧸ V} (hx : x ∈ KH.quotPart S V c)
    (hy : y ∈ KH.quotPart S V d) : x * y ∈ KH.quotPart S V (c + d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«quotPart_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_mul_e6f59560f09b
