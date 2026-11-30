-- Prove2me | Theorems.hex_6e.hex_ab.Thm_GlobalTheory_FinClsLoc_starT_invol
-- name    : GlobalTheory.FinClsLoc.starT_invol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:24.590878+00:00
-- url     : https://prove2.me/theorems/6eab7b96-d6b2-508b-89d9-23dde1809ce0
-- title:
--   Fin Cls Loc: star T invol
-- statement:
--   The Fin Cls Loc construction uses the star T invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalSupportFinitePrimeSet.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalSupportFinitePrimeSet.lean#L28-L33

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHodgeLatticeGermSystem
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTwistedUnitCommutes
import Definitions.hex_ee.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairsSameSimilitude
import Definitions.hex_54.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSupportTwistedHeckeTestFunctionStatement
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormUnitCommutation
import Definitions.hex_cd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalConjTrivializationAtPlaceAwayPStatement
import Definitions.hex_85.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistedNormConclusionTransferRingEquivStatement
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CofinitePlacesRealizePrimes
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjugationStableStructure
import Definitions.hex_f1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutantOfMaximalDegreeElement
import Definitions.hex_4c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCentralizerInjectiveCommutantEq
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqSubmoduleMulLeftImageIntegralClosureOfSeparabl
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedOfIsIntegral
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_dd.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingUnitsIntegralCofinite
import Definitions.hex_4a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalSupportFinitePrimeSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.FinClsLoc

theorem GlobalTheory.FinClsLoc.starT_invol {p : ℕ} [Fact p.Prime] (G : HTGroup p) (K : Type) [CommRing K] [Algebra ℚ K]
    (x : K ⊗[ℚ] G.C) : (starT G.star K (starT G.star K x).unop).unop = x := by sorry
