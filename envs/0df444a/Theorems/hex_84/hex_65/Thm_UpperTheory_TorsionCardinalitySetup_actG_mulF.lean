-- Prove2me | Theorems.hex_84.hex_65.Thm_UpperTheory_TorsionCardinalitySetup_actG_mulF
-- name    : UpperTheory.TorsionCardinalitySetup.actG_mulF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:25:33.274461+00:00
-- url     : https://prove2.me/theorems/8465cffb-0a89-5f7e-80b0-21b37ac3dd1e
-- title:
--   Torsion Cardinality Setup: act G mul F
-- statement:
--   The Torsion Cardinality Setup construction uses the act G mul F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L343-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L343-L356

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

theorem UpperTheory.TorsionCardinalitySetup.actG_mulF (g : G.GAf) (c : 𝓞 D.F) (v : AfP p ⊗[ℚ] VQ D) :
    L.actG g (mulF D c v) = mulF D c (L.actG g v) := by sorry
