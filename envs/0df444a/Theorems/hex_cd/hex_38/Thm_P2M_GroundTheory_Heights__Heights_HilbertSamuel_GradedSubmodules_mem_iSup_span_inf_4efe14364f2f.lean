-- Prove2me | Theorems.hex_cd.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_mem_iSup_span_inf_4efe14364f2f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_mem_iSup_span_inf_4efe14364f2f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:00.343223+00:00
-- url     : https://prove2.me/theorems/cd38c21e-bb6b-5c67-8f2a-04627775faa6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules mem i Sup span inf 4efe14364f2f: P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules mem i Sup span inf 4efe14364f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules mem i Sup span inf 4efe14364f2f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Graded Submodules mem i Sup span inf 4efe14364f2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGradedSubmodules.lean#L124-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGradedSubmodules.lean#L124-L135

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_mem_iSup_span_inf_4efe14364f2f {𝓜 : (K → ℤ) → Submodule S M} (hM : KH.IsMGraded S ι 𝓜) {H : Set M}
    (hH : ∀ x ∈ H, ∃ c, x ∈ 𝓜 c) {x : M} (hx : x ∈ Submodule.span (MRingOver S ι) H) :
    x ∈ ⨆ c, (Submodule.span (MRingOver S ι) H).restrictScalars S ⊓ 𝓜 c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GradedSubmodules».«mem_iSup_span_inf» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_mem_iSup_span_inf_4efe14364f2f
