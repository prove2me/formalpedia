-- Prove2me | Theorems.hex_6b.hex_47.Thm_GlobalTheory_FlagPush_Gen_exists_genPair
-- name    : GlobalTheory.FlagPush.Gen.exists_genPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:15:52.249715+00:00
-- url     : https://prove2.me/theorems/6b47e13e-a6f3-5f94-8465-61e7fbf257e6
-- title:
--   Gen: exists gen Pair
-- statement:
--   The Gen construction uses the exists gen Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPairFlagsDifferingOneStep.lean#L27-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPairFlagsDifferingOneStep.lean#L27-L73

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringRatFuncXResidueZeroStatement
import Definitions.hex_ac.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuativeCriterionVarietiesStatement
import Definitions.hex_07.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearedGenericFlagEqGenericFlagAtSpecialStatement
import Definitions.hex_fd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOfDominantPointAsTriangularMatrixStatement
import Definitions.hex_1a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixElementaryShearPropertiesStatement
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGeneric
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomFunctionFieldOfSpecializesGenericPoi
import Definitions.hex_91.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPairFlagsDifferingOneStep
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
open GlobalTheory GlobalTheory.FlagPush GlobalTheory.FlagPush.Gen

theorem GlobalTheory.FlagPush.Gen.exists_genPair : ∀ (F : Type) [Field F] (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X), Refines E E' φ f → ∀ B ∈ E'.S (genericPoint Y.X), ∀ (τ : ι) (a b : Fin (m τ)), a < b → ∃ ψ₂ : Y.Fn →+* RatFunc Y.Fn, GenPair Y (algebraMap Y.Fn (RatFunc Y.Fn)) ψ₂ ∧ (∀ u : X.Fn, algebraMap Y.Fn (RatFunc Y.Fn) (φ u) = ψ₂ (φ u)) ∧ Par m ⊤ (shear τ a b (RatFunc.X : RatFunc Y.Fn) * (B.map (algebraMap Y.Fn (RatFunc Y.Fn)) * (B.map ψ₂)⁻¹)) := by sorry
