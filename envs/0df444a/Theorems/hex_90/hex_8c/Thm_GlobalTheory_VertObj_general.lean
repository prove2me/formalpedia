-- Prove2me | Theorems.hex_90.hex_8c.Thm_GlobalTheory_VertObj_general
-- name    : GlobalTheory.VertObj.general
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:18:51.498991+00:00
-- url     : https://prove2.me/theorems/908c1fb8-82f8-5522-97e8-949d17a2d324
-- title:
--   Vert Obj: general
-- statement:
--   The Vert Obj construction uses the general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalBoundOnObjects.lean#L231-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalBoundOnObjects.lean#L231-L357

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FRSubEqTopSub
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegreeStatement
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_bd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExistsStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormPullbackDegreeStatement
import Definitions.hex_ff.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCoversStatement
import Definitions.hex_9a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreTwistExistsStatement
import Definitions.hex_20.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBoundStatement
import Definitions.hex_d6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLogBoundPrimeWeightsStatement
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormVanishTrivialMetricStatement
import Definitions.hex_cf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreOfNormsPowerStatement
import Definitions.hex_16.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverAntitoneCombStatement
import Definitions.hex_a3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjects
import Theorems.hex_fa.hex_b7.Thm_FactorialMulEvaluation_Bridge_CrisIncl_FactorialMulEvaluationLemmas_general
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_d7.hex_6b.Thm_GlobalTheory_GeoGraft_Keeps_num
import Theorems.hex_47.hex_1e.Thm_GlobalTheory_MemLoc_BdRField_general
import Theorems.hex_37.hex_4d.Thm_GlobalTheory_QNorm_Defect_general
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
noncomputable section
open GlobalTheory GlobalTheory.VertObj

theorem GlobalTheory.VertObj.general (hP : Hypotheses2) {F : Type} [Field F] [NumberField F] {Y : Var F} {D : ℕ} (hD : Y.dim = D) {R : Type} [Fintype R]
    (ab : Adl (cxSt F) Y) (hab : ab.NefFib) (V₀ : Cover Y) (ρ₀ : R → Adl (cxSt F) Y) (L₀ : R → HermLB V₀.p)
    (h₀ : ∀ r, Reads V₀ (ρ₀ r) (L₀ r) 1) (amp₀ : HermLB V₀.p) {k₀ : ℕ} (hk₀ : 0 < k₀) (ha₀ : Reads V₀ ab amp₀ k₀)
    (num₀ : Form (Cl V₀.p) D) (hn₀ : IsArForm D num₀) :
    ∃ C : ℝ, ∀ (V : Cover Y) (ρ : R → Adl (cxSt F) Y) (L : R → HermLB V.p), (∀ r, Reads V (ρ r) (L r) 1) →
      ∀ (amp : HermLB V.p) (k : ℕ), 0 < k → Reads V ab amp k → ∀ num : Form (Cl V.p) D, IsArForm D num →
      ∀ (S : Finset ℕ) (a : ℕ → ℝ), (∀ l ∈ S, l.Prime ∧ 0 ≤ a l) → (∀ r, ρ₀ r = { ρ r with lg := (ρ₀ r).lg }) →
      (∀ r (v : HeightOneSpectrum (𝓞 F)) (e : TrueGeo.Ext v) (y : AlgPt Y), |(ρ r).lg v e y - (ρ₀ r).lg v e y| ≤
        (if resP v ∈ S then a (resP v) else 0) * (-Real.log (e.w (resP v : AlgebraicClosure F)))) →
      ∀ (u : R → ℝ) (t : ℝ), (∀ r, |u r| ≤ 1) → t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ (V' : Cover Y) (L' : R → HermLB V'.p), (∀ r, Reads V' (ρ r) (L' r) 1) → ∀ num' : Form (Cl V'.p) D,
        IsArForm D num' → -∑ r, u r • cl (L' r) ∈ cone num' (cl '' {N | ∀ l ∈ S, NefOver N l})) →
      |num (fun _ => wtCl amp k L u t) / V.deg - num₀ (fun _ => wtCl amp₀ k₀ L₀ u t) / V₀.deg| ≤
        C * ∑ l ∈ S, a l * Real.log l := by sorry
