-- Prove2me | Theorems.hex_65.hex_2e.Thm_GlobalTheory_OscGauss_kerAlg_exponent
-- name    : GlobalTheory.OscGauss.kerAlg_exponent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:07:39.328273+00:00
-- url     : https://prove2.me/theorems/652ed094-6a85-54e7-926f-56361c712af9
-- title:
--   Osc Gauss: ker Alg exponent
-- statement:
--   The Osc Gauss construction uses the ker Alg exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussianInnerEqInvariantKernel.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussianInnerEqInvariantKernel.lean#L13-L42

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_76.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianInnerEqInvariantKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscGauss

theorem GlobalTheory.OscGauss.kerAlg_exponent {P Q : ℕ} (B : Matrix (Fin P) (Fin Q) ℂ) (C : Matrix (Fin Q) (Fin P) ℂ)
    (h : IsUnit (1 - C * B).det) (a c : Fin P → ℂ) (b d s u : Fin Q → ℂ) :
    -(b ⬝ᵥ s) + -(d ⬝ᵥ u) + (a ⬝ᵥ (1 - B * C)⁻¹ *ᵥ c + d ⬝ᵥ (1 - C * B)⁻¹ *ᵥ b
      + a ⬝ᵥ ((1 - B * C)⁻¹ * B) *ᵥ b + d ⬝ᵥ ((1 - C * B)⁻¹ * C) *ᵥ c) =
    ((a + s ᵥ* C) ⬝ᵥ (c + B *ᵥ u) - s ⬝ᵥ u) -
      (a ᵥ* B + d - s ᵥ* (1 - C * B)) ⬝ᵥ (1 - C * B)⁻¹ *ᵥ (-(b + C *ᵥ c) + (1 - C * B) *ᵥ u) := by sorry
