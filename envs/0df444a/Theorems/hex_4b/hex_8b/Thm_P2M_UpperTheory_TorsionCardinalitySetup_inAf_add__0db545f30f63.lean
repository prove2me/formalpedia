-- Prove2me | Theorems.hex_4b.hex_8b.Thm_P2M_UpperTheory_TorsionCardinalitySetup_inAf_add__0db545f30f63
-- name    : P2M_UpperTheory_TorsionCardinalitySetup_inAf_add__0db545f30f63
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:02:50.79257+00:00
-- url     : https://prove2.me/theorems/4b8b6d81-59e9-5181-9eb4-205d5e98ce74
-- title:
--   P2 M Upper Theory Torsion Cardinality Setup in Af add  0db545f30f63: P2 M Upper Theory Torsion Cardinality Setup in Af add  0db545f30f63
-- statement:
--   The P2 M Upper Theory Torsion Cardinality Setup in Af add  0db545f30f63 construction uses the P2 M Upper Theory Torsion Cardinality Setup in Af add  0db545f30f63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L371-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L371-L372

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

theorem P2M_UpperTheory_TorsionCardinalitySetup_inAf_add__0db545f30f63 (x y : D.La) : inAf D (x + y) = inAf D x + inAf D y := by sorry

alias «UpperTheory».«TorsionCardinalitySetup».«inAf_add'» := P2M_UpperTheory_TorsionCardinalitySetup_inAf_add__0db545f30f63
