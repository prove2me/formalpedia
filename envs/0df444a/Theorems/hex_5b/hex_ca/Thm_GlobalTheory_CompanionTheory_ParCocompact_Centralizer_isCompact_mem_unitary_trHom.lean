-- Prove2me | Theorems.hex_5b.hex_ca.Thm_GlobalTheory_CompanionTheory_ParCocompact_Centralizer_isCompact_mem_unitary_trHom
-- name    : GlobalTheory.CompanionTheory.ParCocompact.Centralizer.isCompact_mem_unitary_trHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:33:43.06713+00:00
-- url     : https://prove2.me/theorems/5bca1b4a-4232-54ae-be90-f4251c8d8e2a
-- title:
--   Centralizer: is Compact mem unitary tr Hom
-- statement:
--   The Centralizer construction uses the is Compact mem unitary tr Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantClosedSubgroupCompactQuotient.lean#L280-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantClosedSubgroupCompactQuotient.lean#L280-L290

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_cb.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantClosedSubgroupCompactQuotient
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact GlobalTheory.CompanionTheory.ParCocompact.Centralizer
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
variable {K E : Type} [Field K] [NumberField K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor

theorem GlobalTheory.CompanionTheory.ParCocompact.Centralizer.isCompact_mem_unitary_trHom (hH : IsUnit H.det) {C : Set (GL (Fin 𝒩') 𝔸[K])} (hC : IsCompact C) :
    IsCompact {w : GL ι (𝔸[K] ⊗[K] E) | w ∈ unitaryPoints K E H 𝔸[K] ∧
      trHom (Module.finBasis K E) 𝔸[K] w ∈ C} := by sorry
