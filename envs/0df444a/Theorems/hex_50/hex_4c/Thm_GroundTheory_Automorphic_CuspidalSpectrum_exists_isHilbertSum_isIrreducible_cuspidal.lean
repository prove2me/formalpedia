-- Prove2me | Theorems.hex_50.hex_4c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_isHilbertSum_isIrreducible_cuspidal
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_isHilbertSum_isIrreducible_cuspidal
-- status  : Open
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:19.37103+00:00
-- url     : https://prove2.me/theorems/504cca00-1010-5495-a842-3688a7055a6c
-- title:
--   Cuspidal Spectrum: exists is Hilbert Sum is Irreducible cuspidal
-- statement:
--   The Cuspidal Spectrum construction uses the exists is Hilbert Sum is Irreducible cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness.lean#L84-L91

import Mathlib
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_isHilbertSum_isIrreducible_cuspidal :
    ∃ s : Set (Submodule ℂ (cuspidalL2 μ)),
      ∃ _ : ∀ V : s, CompleteSpace (V : Submodule ℂ (cuspidalL2 μ)),
      ∃ hinv : ∀ V : s, (cuspRep μ).IsInvariant V,
      IsHilbertSum ℂ (fun V : s => (V : Submodule ℂ (cuspidalL2 μ)))
        (fun V => (V : Submodule ℂ (cuspidalL2 μ)).subtypeₗᵢ) ∧
      ∀ V : s, ((cuspRep μ).restrict V (hinv V)).IsIrreducible := by sorry
