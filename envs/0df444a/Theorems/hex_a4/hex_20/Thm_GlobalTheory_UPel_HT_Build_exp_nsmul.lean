-- Prove2me | Theorems.hex_a4.hex_20.Thm_GlobalTheory_UPel_HT_Build_exp_nsmul
-- name    : GlobalTheory.UPel.HT.Build.exp_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:07:27.072599+00:00
-- url     : https://prove2.me/theorems/a4204891-ddb4-542e-a6db-559c0dd86574
-- title:
--   Build: exp nsmul
-- statement:
--   The Build construction uses the exp nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarrisTaylorObjectOfPeriod.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarrisTaylorObjectOfPeriod.lean#L17-L26

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_e0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianVarietyOfHalvedPeriodMapStatement
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointIffBiextensionPullbacksIsomorphicStatement
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedBundleKernelKilledOfComplexPointsStatement
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionOfComplexExpIntertwinesActionStatement
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeToPTateSimilitudeComplexTorusStatement
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfPoincareKernelComplexStatement
import Definitions.hex_b9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectOfPeriod
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Build

theorem GlobalTheory.UPel.HT.Build.exp_nsmul {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ} (e : (Fin g → ℂ) → (Over.mk (𝟙 (Sp ℂ)) ⟶ A))
    (hadd : ∀ z w, e (z + w) = e z * e w) (z : Fin g → ℂ) : ∀ n : ℕ, e (n • z) = e z ^ n := by sorry
