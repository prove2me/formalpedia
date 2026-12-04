-- Prove2me | Theorems.hex_96.hex_9a.Thm_GlobalTheory_FieldSize_InRay_weberSet_subset
-- name    : GlobalTheory.FieldSize.InRay.weberSet_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:00:01.694619+00:00
-- url     : https://prove2.me/theorems/969ac66d-9c69-5ae4-a08f-1e6549c02e4e
-- title:
--   In Ray: weber Set subset
-- statement:
--   The In Ray construction uses the weber Set subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberSetSubsetRayField.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberSetSubsetRayField.lean#L54-L60

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardEqIffStabilizer
import Definitions.hex_b9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PrincipalRayPrimesSplitCompletelyWeberValues
import Definitions.hex_21.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberSetSubsetRayField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.InRay
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped IntermediateField

theorem GlobalTheory.FieldSize.InRay.weberSet_subset :
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsTotallyComplex K], Module.finrank ℚ K = 2 →
      discr K < -4 → ∀ L : PeriodPair, (∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z) →
      ∀ n : ℕ, Odd n → 3 ≤ n → ∀ (R : IntermediateField K ℂ) [NumberField R] [IsAbelianGalois K R],
      _root_.GlobalTheory.FieldSize.IsRay R (Ideal.span {(n : 𝓞 K)}) → _root_.GlobalTheory.FieldSize.weberSet L n ⊆ R := by sorry
