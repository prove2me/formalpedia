-- Prove2me | Theorems.hex_c9.hex_80.Thm_UpperTheory_arithmetic_function_induced_bound
-- name    : UpperTheory.arithmetic_function_induced_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:56:24.682803+00:00
-- url     : https://prove2.me/theorems/c980c8e7-1d8f-5b8e-9926-1d2964dacc39
-- title:
--   Upper Theory: arithmetic function induced bound
-- statement:
--   The Upper Theory construction uses the arithmetic function induced bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArithmeticFunctionInducedBound.lean#L179-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArithmeticFunctionInducedBound.lean#L179-L251

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Definitions.hex_01.hex_28.Def_Development_AutomorphicArithmetic_DivisorFrames_ArithmeticFunctionInducedBound
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical
open UpperTheory.VertGlob GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.ArInt GlobalTheory.TrivFlag MvPolynomial

theorem UpperTheory.arithmetic_function_induced_bound :
    GlobalTheory.CovTop.Hypotheses2 → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : TrueGeo.Model Y) (ι : Type) [Fintype ι] (A : ι → Adl (cxSt F) Y) (L : ι → HermLB M.p) (m : ℕ+) (Ψ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ), (∀ i, (A i).Induced M (L i) m 0) → (haveI := M.ar.isIntegral; GlobalTheory.ArInt.IsArFun L Y.dim Ψ) → ∀ (p : ℕ) [Fact p.Prime] (i₀ i₁ : ι), A i₁ = { A i₀ with lg := (A i₁).lg } → ∀ (c : ℝ), 0 ≤ c → (∀ v e y, |(A i₀).lg v e y - (A i₁).lg v e y| ≤ (if resP v = p then c else 0) * (-Real.log (e.w (resP v : AlgebraicClosure F)))) → ∀ d : ℕ, Y.dim = d → ∃ (Q : TrueGeo.Model Y) (_ : IsIntegral Q.X) (_ : IsLocallyNoetherian Q.X) (N : ι → LB Q.X) (s : ∀ k, (N k).ι → Q.X.functionFieldˣ) (M₀ : LB Q.X) (hM₀ : M₀.IsLB) (r : M₀.ι → Q.X.functionFieldˣ) (hr : IsRatSec M₀ r), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Q.X ∧ (∀ k, (N k).IsLB) ∧ (∀ v k, GReads Q v (N k) (s k) (fun e y => ((m : ℕ) : ℝ) * lam (A k) v e y)) ∧ (∀ v, GReads Q v M₀ r (fun e y => ((m : ℕ) : ℝ) * (lam (A i₀) v e y - lam (A i₁) v e y))) ∧ (∀ z, (divOfRatSec hM₀ hr).mult z ≠ 0 → (p : 𝓞 F) ∈ (Q.p z).asIdeal) ∧ ∀ ν : Fin d → ι, Ψ ((MvPolynomial.X i₀ - MvPolynomial.X i₁) * ∏ j, MvPolynomial.X (ν j)) = Real.log p * ∑ᶠ z : Q.X, (((divOfRatSec hM₀ hr).mult z * pdeg p (fun j => N (ν j)) z : ℤ) : ℝ) := by sorry
