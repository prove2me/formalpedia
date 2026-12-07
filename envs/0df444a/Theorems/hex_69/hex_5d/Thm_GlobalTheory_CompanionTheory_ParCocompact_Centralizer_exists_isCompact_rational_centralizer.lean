-- Prove2me | Theorems.hex_69.hex_5d.Thm_GlobalTheory_CompanionTheory_ParCocompact_Centralizer_exists_isCompact_rational_centralizer
-- name    : GlobalTheory.CompanionTheory.ParCocompact.Centralizer.exists_isCompact_rational_centralizer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:33:04.992051+00:00
-- url     : https://prove2.me/theorems/695d4bb7-5180-5511-be91-fe6b3a5dbb2e
-- title:
--   Centralizer: exists is Compact rational centralizer
-- statement:
--   The Centralizer construction uses the exists is Compact rational centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantClosedSubgroupCompactQuotient.lean#L240-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantClosedSubgroupCompactQuotient.lean#L240-L278

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_cb.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantClosedSubgroupCompactQuotient
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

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

theorem GlobalTheory.CompanionTheory.ParCocompact.Centralizer.exists_isCompact_rational_centralizer (hH : IsUnit H.det) {m : Type} [Finite m]
    (S : m → Matrix ι ι (K ⊗[K] E)) (G₀ : Subgroup (GL ι (𝔸[K] ⊗[K] E)))
    (hU : G₀ ≤ unitaryPoints K E H 𝔸[K])
    (hS : ∀ g ∈ G₀, ∀ k, (g : Matrix ι ι (𝔸[K] ⊗[K] E)) * (S k).map (baseMap (Algebra.ofId K 𝔸[K])) =
      (S k).map (baseMap (Algebra.ofId K 𝔸[K])) * g)
    {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ g ∈ G₀, ∀ x : Fin 𝒩' → K, x ≠ 0 →
      ε ≤ Reduction.height (trHom (Module.finBasis K E) 𝔸[K] g) x) :
    ∃ C : Set (GL (Fin 𝒩') 𝔸[K]), IsCompact C ∧ ∀ u ∈ G₀, ∃ M ∈ ratCent S,
      M ∈ unitaryPoints K E H K ∧
      trHom (Module.finBasis K E) 𝔸[K] ((diagGL (Algebra.ofId K 𝔸[K]) M)⁻¹ * u) ∈ C := by sorry
