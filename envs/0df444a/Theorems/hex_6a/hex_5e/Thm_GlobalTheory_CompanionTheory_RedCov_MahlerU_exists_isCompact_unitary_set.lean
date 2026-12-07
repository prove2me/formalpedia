-- Prove2me | Theorems.hex_6a.hex_5e.Thm_GlobalTheory_CompanionTheory_RedCov_MahlerU_exists_isCompact_unitary_set
-- name    : GlobalTheory.CompanionTheory.RedCov.MahlerU.exists_isCompact_unitary_set
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:34.835966+00:00
-- url     : https://prove2.me/theorems/6a5e0d14-1c10-5e20-b7dc-75eea1ce5cbd
-- title:
--   Mahler U: exists is Compact unitary set
-- statement:
--   The Mahler U construction uses the exists is Compact unitary set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryPointsHeightBoundCompact.lean#L127-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryPointsHeightBoundCompact.lean#L127-L272

import Mathlib
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_d8.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundCompact
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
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
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor isTopologicalRing_tensor
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.MahlerU
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))
variable [NumberField K]

theorem GlobalTheory.CompanionTheory.RedCov.MahlerU.exists_isCompact_unitary_set (hH : IsUnit H.det)
    (Y : Set (unitaryPoints K E H 𝔸[K])) {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ u ∈ Y, ∀ x : Fin 𝒩' → K, x ≠ 0 →
      ε ≤ Reduction.height (trHom (Module.finBasis K E) 𝔸[K] (u : GL ι (𝔸[K] ⊗[K] E))) x) :
    ∃ Ω : Set (unitaryPoints K E H 𝔸[K]), IsCompact Ω ∧ ∀ u ∈ Y,
      ∃ θ ∈ (unitaryDiagonal K H).range, θ⁻¹ * u ∈ Ω := by sorry
