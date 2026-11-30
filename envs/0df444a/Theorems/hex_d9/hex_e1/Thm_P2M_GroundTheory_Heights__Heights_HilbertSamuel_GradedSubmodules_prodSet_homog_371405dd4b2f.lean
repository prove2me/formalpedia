-- Prove2me | Theorems.hex_d9.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_prodSet_homog_371405dd4b2f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_prodSet_homog_371405dd4b2f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:30.574618+00:00
-- url     : https://prove2.me/theorems/d9e19e13-5d3c-54a5-8d77-bba9fe3124ae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules prod Set homog 371405dd4b2f: P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules prod Set homog 371405dd4b2f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules prod Set homog 371405dd4b2f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules prod Set homog 371405dd4b2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGradedSubmodules.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGradedSubmodules.lean#L90-L93

import Mathlib
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_64.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubmodules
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GradedSubmodules
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_prodSet_homog_371405dd4b2f {𝓜 : (K → ℤ) → Submodule S M} (hM : KH.IsMGraded S ι 𝓜) (P : Ideal (MRingOver S ι)) :
    ∀ y ∈ prodSet 𝓜 P, ∃ c, y ∈ 𝓜 c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GradedSubmodules».«prodSet_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_prodSet_homog_371405dd4b2f
