-- Prove2me | Theorems.hex_88.hex_9f.Thm_GlobalTheory_K4_TopUnits_mem_ringOfIntegers_of_hol
-- name    : GlobalTheory.K4.TopUnits.mem_ringOfIntegers_of_hol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:26:38.621425+00:00
-- url     : https://prove2.me/theorems/889fe7d9-3f0b-521d-bb10-3705f84d69ec
-- title:
--   Top Units: mem ring Of Integers of hol
-- statement:
--   The Top Units construction uses the mem ring Of Integers of hol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemRingOfIntegersOfHol.lean#L52-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemRingOfIntegersOfHol.lean#L52-L99

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_3d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZeroStatement
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvariantPrincipalCongruenceStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTowerStatement
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Polynomial
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TopUnits
open GlobalTheory.KZ GlobalTheory.Sieg
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.K4.TopUnits.mem_ringOfIntegers_of_hol [IsAlgClosure ℚ Ω] (X : Tower Ω ε) {M : ℕ} (hM : M ≠ 0) {f : X.K} (hf : f ∈ topL X M)
    (hh : ∀ γ : SL(2, ℤ), X.sl (ofSL γ) f ∈ holSub X) :
    letI := algPoly X (CongruenceSubgroup.Gamma M)
    (⟨f, hf⟩ : topL X M) ∈ FunctionField.ringOfIntegers Ω (topL X M) := by sorry
