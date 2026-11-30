-- Prove2me | Theorems.hex_ba.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_smul_top_eq_span_4c383bd4553b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_smul_top_eq_span_4c383bd4553b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:02.496639+00:00
-- url     : https://prove2.me/theorems/ba64b5a0-9655-5900-a459-be8565c0b480
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules smul top eq span 4c383bd4553b: P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules smul top eq span 4c383bd4553b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules smul top eq span 4c383bd4553b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules smul top eq span 4c383bd4553b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGradedSubmodules.lean#L95-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGradedSubmodules.lean#L95-L122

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_smul_top_eq_span_4c383bd4553b {𝓜 : (K → ℤ) → Submodule S M} (hM : KH.IsMGraded S ι 𝓜) {P : Ideal (MRingOver S ι)}
    (hP : IsMultiHomogIdeal P) :
    (P • ⊤ : Submodule (MRingOver S ι) M) = Submodule.span (MRingOver S ι) (prodSet 𝓜 P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GradedSubmodules».«smul_top_eq_span» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_smul_top_eq_span_4c383bd4553b
