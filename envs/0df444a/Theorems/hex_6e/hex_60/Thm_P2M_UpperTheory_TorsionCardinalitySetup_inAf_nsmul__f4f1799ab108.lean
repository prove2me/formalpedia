-- Prove2me | Theorems.hex_6e.hex_60.Thm_P2M_UpperTheory_TorsionCardinalitySetup_inAf_nsmul__f4f1799ab108
-- name    : P2M_UpperTheory_TorsionCardinalitySetup_inAf_nsmul__f4f1799ab108
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:17.71077+00:00
-- url     : https://prove2.me/theorems/6e6071e0-a833-574b-89b8-a4aef7816240
-- title:
--   P2 M Upper Theory Torsion Cardinality Setup in Af nsmul  f4f1799ab108: P2 M Upper Theory Torsion Cardinality Setup in Af nsmul  f4f1799ab108
-- statement:
--   The P2 M Upper Theory Torsion Cardinality Setup in Af nsmul  f4f1799ab108 construction uses the P2 M Upper Theory Torsion Cardinality Setup in Af nsmul  f4f1799ab108 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L510-L513
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L510-L513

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
variable {p : ℕ} [Fact p.Prime] {D : Datum p}

theorem P2M_UpperTheory_TorsionCardinalitySetup_inAf_nsmul__f4f1799ab108 (k : ℕ) (x : D.La) : inAf D (k • x) = k • inAf D x := by sorry

alias «UpperTheory».«TorsionCardinalitySetup».«inAf_nsmul'» := P2M_UpperTheory_TorsionCardinalitySetup_inAf_nsmul__f4f1799ab108
