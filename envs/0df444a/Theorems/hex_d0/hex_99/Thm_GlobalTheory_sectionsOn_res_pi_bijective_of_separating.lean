-- Prove2me | Theorems.hex_d0.hex_99.Thm_GlobalTheory_sectionsOn_res_pi_bijective_of_separating
-- name    : GlobalTheory.sectionsOn_res_pi_bijective_of_separating
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:30.769496+00:00
-- url     : https://prove2.me/theorems/d099c8a6-cd72-5a5e-991b-3c7d2f760e85
-- title:
--   Global Theory: sections On res pi bijective of separating
-- statement:
--   The Global Theory construction uses the sections On res pi bijective of separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleLengthDisjointSupport.lean#L12-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleLengthDisjointSupport.lean#L12-L65

import Mathlib
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_07.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleLengthDisjointSupport
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open GlobalTheory GlobalTheory.QCoh
set_option autoImplicit false
noncomputable section
open GlobalTheory

theorem GlobalTheory.sectionsOn_res_pi_bijective_of_separating {X : Scheme.{0}} (F : X.Modules) [IsFiniteQC F]
    (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)] {ι : Type} [Fintype ι] (W : ι → X.Opens)
    (hcov : support F ⊆ ⋃ i, (W i : Set X))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ support F, x ∈ W i → x ∉ W j) :
    Function.Bijective
      (LinearMap.pi fun i => sectionsOn.res R F (le_top : W i ≤ ⊤) :
        sectionsOn F ⊤ →ₗ[R] ∀ i, sectionsOn F (W i)) := by sorry
