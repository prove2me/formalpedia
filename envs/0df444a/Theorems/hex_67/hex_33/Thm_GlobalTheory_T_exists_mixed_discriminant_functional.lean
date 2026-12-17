-- Prove2me | Theorems.hex_67.hex_33.Thm_GlobalTheory_T_exists_mixed_discriminant_functional
-- name    : GlobalTheory.T.exists_mixed_discriminant_functional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:01:28.27206+00:00
-- url     : https://prove2.me/theorems/67331bd7-a600-5f4c-9600-d2971eb16519
-- title:
--   T: exists mixed discriminant functional
-- statement:
--   The T construction uses the exists mixed discriminant functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedDiscriminantFunctionalStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedDiscriminantFunctionalStatement.lean#L13-L14

import Mathlib
import Definitions.hex_f3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctional
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_26.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctionalStatement
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_mixed_discriminant_functional : ∀ (κ : Type) [Fintype κ] (D : ℕ) (C : κ → Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ) (M : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ), ∃ Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ, ∀ n : κ → ℝ, Λ (lin n ^ D) = mix D (∑ i, (n i : ℂ) • C i) M := by sorry
