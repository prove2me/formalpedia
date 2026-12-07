-- Prove2me | Theorems.hex_c0.hex_3a.Thm_GlobalTheory_VolBr_Pair_max_principle_near
-- name    : GlobalTheory.VolBr.Pair.max_principle_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:22:09.990486+00:00
-- url     : https://prove2.me/theorems/c03ac74a-5471-5e78-9750-e9b78374a2a1
-- title:
--   Pair: max principle near
-- statement:
--   The Pair construction uses the max principle near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxPrincipleNear.lean#L31-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxPrincipleNear.lean#L31-L96

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousReadOnAffineOpenRingHomsStatement
import Definitions.hex_10.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMaxPrincipleWeightedFiniteTypeIntStatement
import Definitions.hex_0c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairNormIndependentOfFramesStatement
import Definitions.hex_af.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxPrincipleNear
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.Pair.max_principle_near : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D → ∀ (P : Pair p), ∀ s : X.functionField, s ∈ P.H 0 1 → s ≠ 0 → ∀ δ : ℝ, 0 < δ → ∀ (σ : k →+* ℂ) (y₀ : CxPts p σ), ∃ (W : Set (CxPts p σ)) (ρ : ℝ), W ∈ 𝓝 y₀ ∧ 0 < ρ ∧ ∀ (N : ℕ) (f : X.functionField) (R : ℝ), f ∈ P.H N 0 → (∀ (σ' : k →+* ℂ) (y : CxPts p σ'), ρ ≤ P.nu 0 1 σ' y s → P.nu N 0 σ' y f ≤ R) → ∀ y ∈ W, P.nu N 0 σ y f ≤ Real.exp (δ * N) * R := by sorry
