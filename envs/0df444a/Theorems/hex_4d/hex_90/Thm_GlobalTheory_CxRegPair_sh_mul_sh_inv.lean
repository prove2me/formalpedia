-- Prove2me | Theorems.hex_4d.hex_90.Thm_GlobalTheory_CxRegPair_sh_mul_sh_inv
-- name    : GlobalTheory.CxRegPair.sh_mul_sh_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:47:50.412327+00:00
-- url     : https://prove2.me/theorems/4d9061c3-d92a-54e1-bec8-2dc6a6455709
-- title:
--   Cx Reg Pair: sh mul sh inv
-- statement:
--   The Cx Reg Pair construction uses the sh mul sh inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairFormRatioLocalScalarNorm.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairFormRatioLocalScalarNorm.lean#L28-L30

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

theorem GlobalTheory.CxRegPair.sh_mul_sh_inv (G : HTGroup p) (c : G.Cˣ) : sh G (c : G.C) * sh G ((c⁻¹ : G.Cˣ) : G.C) = 1 := by sorry
