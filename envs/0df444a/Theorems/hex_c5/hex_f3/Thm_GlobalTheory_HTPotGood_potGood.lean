-- Prove2me | Theorems.hex_c5.hex_f3.Thm_GlobalTheory_HTPotGood_potGood
-- name    : GlobalTheory.HTPotGood.potGood
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:02:55.342204+00:00
-- url     : https://prove2.me/theorems/c5f3785b-1c88-5e96-a740-4d940cf76105
-- title:
--   HTPot Good: pot Good
-- statement:
--   The HTPot Good construction uses the pot Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorModuliObjectPotentiallyGoodReduction.lean#L22-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorModuliObjectPotentiallyGoodReduction.lean#L22-L46

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_70.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulRelDimEqFinrankHarrisTaylorLatticeStatement
import Definitions.hex_91.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingLieMultiplicityZeroCharZeroStatement
import Definitions.hex_55.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialGoodReductionOfOrderLeftActionStatement
import Definitions.hex_71.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialGoodReductionOfLieMultZeroStatement
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_54.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorModuliObjectPotentiallyGoodReduction
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.HTPotGood

theorem GlobalTheory.HTPotGood.potGood : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [Field K] [CharZero K] [Algebra V K] [IsFractionRing V K] (β : R →+* K) (o : Obj b N (spMap β)), (2 * D.a < Module.finrank ℚ D.F ∨ (D.IsDivision ∧ D.n < 2 * D.m)) → GlobalTheory.SS.PotModel V K o.A (fun _ _ _ G _ => IsAbelianScheme G) := by sorry
