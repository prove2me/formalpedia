-- Prove2me | Theorems.hex_aa.hex_6a.Thm_GlobalTheory_LieSmooth_grNorm_latC_eq_inv_iSup
-- name    : GlobalTheory.LieSmooth.grNorm_latC_eq_inv_iSup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:44:47.082511+00:00
-- url     : https://prove2.me/theorems/aa6a4094-4f3e-5c6b-9fdd-530a30a1925e
-- title:
--   Lie Smooth: gr Norm lat C eq inv i Sup
-- statement:
--   The Lie Smooth construction uses the gr Norm lat C eq inv i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimum.lean#L86-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimum.lean#L86-L136

import Mathlib
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealFgNeBot
import Definitions.hex_5f.hex_61.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_HnStepEqOfNorm
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_41.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealNormSuccessiveMinimum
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
open GlobalTheory GlobalTheory.LieSmooth

theorem GlobalTheory.LieSmooth.grNorm_latC_eq_inv_iSup : ∀ {K : Type} [Field K] [NumberField K] {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] (j : K →+* C) {n r : ℕ} (L : Submodule (𝓞 K) (Fin n → K)) (v : Fin r → Fin n → K) (i : Fin r), Full L → LinearIndependent K v → 0 < (⨆ a : grIdeal L v i, ‖j a‖) ∧ sInf {ρ : ℝ | ∃ d : Fin r → C, d i ≠ 0 ∧ (∀ k, i < k → d k = 0) ∧ (∑ k, d k • fun m => j (v k m)) ∈ latC j L ∧ ρ = ‖d i‖⁻¹} = (⨆ a : grIdeal L v i, ‖j a‖)⁻¹ := by sorry
