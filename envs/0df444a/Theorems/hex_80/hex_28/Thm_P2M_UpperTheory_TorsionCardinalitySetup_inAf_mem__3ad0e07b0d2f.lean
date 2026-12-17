-- Prove2me | Theorems.hex_80.hex_28.Thm_P2M_UpperTheory_TorsionCardinalitySetup_inAf_mem__3ad0e07b0d2f
-- name    : P2M_UpperTheory_TorsionCardinalitySetup_inAf_mem__3ad0e07b0d2f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:06.138608+00:00
-- url     : https://prove2.me/theorems/802831a6-2d3e-5663-8f9b-9ac40eb254b3
-- title:
--   P2 M Upper Theory Torsion Cardinality Setup in Af mem  3ad0e07b0d2f: P2 M Upper Theory Torsion Cardinality Setup in Af mem  3ad0e07b0d2f
-- statement:
--   The P2 M Upper Theory Torsion Cardinality Setup in Af mem  3ad0e07b0d2f construction uses the P2 M Upper Theory Torsion Cardinality Setup in Af mem  3ad0e07b0d2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L377-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L377-L378

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open scoped TensorProduct
open UpperTheory UpperTheory.TorsionCardinalitySetup
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : Link D G)

theorem P2M_UpperTheory_TorsionCardinalitySetup_inAf_mem__3ad0e07b0d2f (x : D.La) : inAf D x ∈ LaHat D := by sorry

alias «UpperTheory».«TorsionCardinalitySetup».«inAf_mem'» := P2M_UpperTheory_TorsionCardinalitySetup_inAf_mem__3ad0e07b0d2f
