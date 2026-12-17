-- Prove2me | Theorems.hex_89.hex_09.Thm_GlobalTheory_T_graded_ideal_norm_successive_minimum
-- name    : GlobalTheory.T.graded_ideal_norm_successive_minimum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:14.759506+00:00
-- url     : https://prove2.me/theorems/89098197-45fc-5980-8fe5-18ee12cc218b
-- title:
--   T: graded ideal norm successive minimum
-- statement:
--   The T construction uses the graded ideal norm successive minimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimumStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimumStatement.lean#L12-L13

import Mathlib
import Definitions.hex_41.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealNormSuccessiveMinimum
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_db.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealNormSuccessiveMinimumStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.graded_ideal_norm_successive_minimum : ∀ {K : Type} [Field K] [NumberField K] {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] (j : K →+* C) {n r : ℕ} (L : Submodule (𝓞 K) (Fin n → K)) (v : Fin r → Fin n → K) (i : Fin r), Full L → LinearIndependent K v → 0 < (⨆ a : grIdeal L v i, ‖j a‖) ∧ sInf {ρ : ℝ | ∃ d : Fin r → C, d i ≠ 0 ∧ (∀ k, i < k → d k = 0) ∧ (∑ k, d k • fun m => j (v k m)) ∈ latC j L ∧ ρ = ‖d i‖⁻¹} = (⨆ a : grIdeal L v i, ‖j a‖)⁻¹ := by sorry
