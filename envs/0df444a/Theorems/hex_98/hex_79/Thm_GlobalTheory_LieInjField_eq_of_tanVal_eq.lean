-- Prove2me | Theorems.hex_98.hex_79.Thm_GlobalTheory_LieInjField_eq_of_tanVal_eq
-- name    : GlobalTheory.LieInjField.eq_of_tanVal_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T22:49:28.946054+00:00
-- url     : https://prove2.me/theorems/9879d322-ac40-5129-9ad8-c26bf791d00e
-- title:
--   Lie Inj Field: eq of tan Val eq
-- statement:
--   The Lie Inj Field construction uses the eq of tan Val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmpFormEqZeroOfTangent.lean#L84-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmpFormEqZeroOfTangent.lean#L84-L134

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_13.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamComparisonBijectiveCupSmooth
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeOfCrystallineComparisonStatement
import Definitions.hex_ea.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafComparisonInjectiveStatement
import Definitions.hex_61.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormValueOnTangentVectorEqZeroOfGlobalFormZeroStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_9a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieBasisSmoothCommGroupSchemeFieldStatement
import Definitions.hex_5a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormTangentValueMulAbelianSchemeStatement
import Definitions.hex_a1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackFormVanishesTangentsOfLieBasisStatement
import Definitions.hex_18.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpFormEqZeroOfPullbackVanishingStatement
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpFormEqZeroOfTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieInjField

theorem GlobalTheory.LieInjField.eq_of_tanVal_eq : GlobalTheory.Published.CrystallineSmoothLift → GlobalTheory.Published.AbelianHodgeDeRham → ∀ (K : Type) [Field K] (B : Over (Sp K)) [GrpObj B] (g : ℕ), IsAbelianScheme B → SmoothOfRelativeDimension g B.hom → ∀ v w : epsR K ⟶ B, IsTangent v → IsTangent w → (∀ f : Form (B.hom ≫ 𝟙 (Sp K)), tanVal v f = tanVal w f) → v = w := by sorry
