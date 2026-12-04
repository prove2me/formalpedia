-- Prove2me | Theorems.hex_81.hex_b4.Thm_GlobalTheory_CxRegPair_commute_mul_inv_of_sim
-- name    : GlobalTheory.CxRegPair.commute_mul_inv_of_sim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:45:18.255397+00:00
-- url     : https://prove2.me/theorems/81b4fc15-947e-59c5-8e25-28db6e5c6206
-- title:
--   Cx Reg Pair: commute mul inv of sim
-- statement:
--   The Cx Reg Pair construction uses the commute mul inv of sim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairFormRatioLocalScalarNorm.lean#L32-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairFormRatioLocalScalarNorm.lean#L32-L51

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Definitions.hex_f8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFixedUnitClassesCentralizerRegularStatement
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_4a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalSupportFinitePrimeSet
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHodgeLatticeGermSystem
import Definitions.hex_6c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSupportTwistedHeckeTestFunction
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormUnitCommutation
import Definitions.hex_6b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalConjTrivializationAtPlaceAwayP
import Definitions.hex_6d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistedNormConclusionTransferRingEquiv
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CofinitePlacesRealizePrimes
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjugationStableStructure
import Definitions.hex_c4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyKottwitzLatticeSeparableMinpolyStatement
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyTauFixedUnitCentralizerIsNormStatement
import Definitions.hex_c3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairFormRatioLocalScalarNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CxRegPair
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CxRegPair.commute_mul_inv_of_sim (G : HTGroup p) (β β₁ γ : G.Cˣ) (c : ℚ)
    (h : (γ : G.C) * β * sh G γ = algebraMap ℚ G.C c * β)
    (h₁ : (γ : G.C) * β₁ * sh G γ = algebraMap ℚ G.C c * β₁) :
    Commute ((β : G.C) * ((β₁⁻¹ : G.Cˣ) : G.C)) (γ : G.C) := by sorry
