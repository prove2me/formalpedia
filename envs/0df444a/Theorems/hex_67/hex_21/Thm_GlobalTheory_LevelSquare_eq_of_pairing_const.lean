-- Prove2me | Theorems.hex_67.hex_21.Thm_GlobalTheory_LevelSquare_eq_of_pairing_const
-- name    : GlobalTheory.LevelSquare.eq_of_pairing_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:46:19.129168+00:00
-- url     : https://prove2.me/theorems/6721f09e-2527-533e-ab3d-d283f7a4038a
-- title:
--   Level Square: eq of pairing const
-- statement:
--   The Level Square construction uses the eq of pairing const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelEqOfPowEqOfHasTh.lean#L51-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelEqOfPowEqOfHasTh.lean#L51-L87

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelEqOfPowEqOfHasTh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.LevelSquare

theorem GlobalTheory.LevelSquare.eq_of_pairing_const {H U I : Type} [CommGroup H] [CommGroup U] [Fintype I] {n r k : ℕ} (hn : Odd n)
    (e : H →* H →* U) (skew : ∀ x y, e y x = (e x y)⁻¹) (hH : ∀ x : H, x ^ n ^ r = 1)
    (iso : ∀ x y, x ^ k = 1 → y ^ k = 1 → e x y = 1) (nd : ∀ x, (∀ y, e x y = 1) → x = 1) (y z : I → H)
    (hyz : ∀ i j, e (y i) (y j) = e (z i) (z j)) (hk : ∀ i, y i ^ k = z i ^ k)
    (span : ∀ x, ∃ a : I → ℤ, x = ∏ i, y i ^ a i) (T : Set (I → ℤ)) (hT : ∀ x, ∃ t ∈ T, ∃ a, x = t + n • a) (c : U)
    (hc : ∀ t ∈ T, e (∏ i, z i ^ t i) ((∏ i, y i ^ t i) / ∏ i, z i ^ t i) = c) : y = z := by sorry
