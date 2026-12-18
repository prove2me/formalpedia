-- Prove2me | Theorems.hex_99.hex_54.Thm_GlobalTheory_HeckeApprox_isInt_mul
-- name    : GlobalTheory.HeckeApprox.isInt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:37:58.094212+00:00
-- url     : https://prove2.me/theorems/99542eaa-e707-53ff-86ed-deed7458dbd6
-- title:
--   Hecke Approx: is Int mul
-- statement:
--   The Hecke Approx construction uses the is Int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntIntCast.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntIntCast.lean#L33-L34

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_c1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLatticeStatement
import Definitions.hex_4b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorBundlePullback
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedIntCastLeIff
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmul
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeDegreeNeg
import Definitions.hex_b8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitConstant
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqNsmulOfActs
import Definitions.hex_d7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeNatMulFiniteAdeleAwayPIntegralStatement
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeNsmulEndomorphismPreservesCompletioStatement
import Definitions.hex_8d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorActionFormEqSimilitudeMulStatement
import Definitions.hex_f0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorMulIntegralUnitFiniteAdelesAwayPStatement
import Definitions.hex_f6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdeleUnitCongruenceSequence
import Definitions.hex_17.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEndomorphismIntegralApproximation
import Definitions.hex_94.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntIntCast
import Theorems.hex_1a.hex_f1.Thm_GlobalTheory_AdelicSim_isInt_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeApprox
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.HeckeApprox.isInt_mul {a b : AfP p} (ha : IsIntAf a) (hb : IsIntAf b) : IsIntAf (a * b) := by sorry
