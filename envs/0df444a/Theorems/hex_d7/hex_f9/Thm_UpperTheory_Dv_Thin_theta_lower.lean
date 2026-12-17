-- Prove2me | Theorems.hex_d7.hex_f9.Thm_UpperTheory_Dv_Thin_theta_lower
-- name    : UpperTheory.Dv.Thin.theta_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:56.809468+00:00
-- url     : https://prove2.me/theorems/d7f9c963-6c0e-585c-9aaf-643b54a90f51
-- title:
--   Thin: theta lower
-- statement:
--   The Thin construction uses the theta lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ThinCore.lean#L134-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ThinCore.lean#L134-L199

import Mathlib
import Definitions.hex_8d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPhiHatIndPhi
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRulesExistAndCusp
import Definitions.hex_5b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaGeneratorPointwiseBoundOrthonormalFrame
import Definitions.hex_a9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IntegralityBoundOfFamilyContainingScaledThetaRul
import Definitions.hex_c0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBlockProductMemIntegralHarmonic
import Definitions.hex_97.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumLeFinsumOfSurjectsOntoFinset
import Definitions.hex_0d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIsNabUncond
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Definitions.hex_26.hex_b0.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ThinCore
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_d2.hex_79.Thm_GlobalTheory_CovTop_Deep_Good_rd
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.RawThetaSup GlobalTheory.BlockTh
noncomputable section
open UpperTheory UpperTheory.Dv UpperTheory.Dv.Thin
variable {D : D7} {j : ℕ} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r}
  {dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r}
set_option maxHeartbeats 1000000

theorem UpperTheory.Dv.Thin.theta_lower (hLw : Laws D j Xo c U dict) {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ}
    (hDom : Dom a n) [StarRing (𝓞 D.host.E)] {nab : NabV Xo c} (hnab : IsNab Xo c nab) (α : 𝓞 D.host.E)
    (hα : α * H.bar α = (l.M : 𝓞 D.host.E)) (hMb : l.Mb = Ideal.span {H.bar α})
    {P : MvPolynomial (LtN Dw n) c.F} (hP : P ∈ harmA c a n) (hB : IsBlockProd P) (hdeg : P.totalDegree = Formalism.L2.Pj.DF Dw a)
    {g : (Fin n → LevQ Dw l) → Rul Xo c} (hg : ∀ q, IsThRule Xo c nab (fun b => levRep (q b)) P (g q))
    (hs : ∀ q, g q ∈ sec Xo c a n) {R0 : ℝ} {m : ℕ} (hrun : GlobalTheory.EtaAn.RunOK D.host.E D.R.r (Formalism.L2.Pj.DF Dw a) l.M R0 m)
    (hm : Dw.q ≤ m) {tableLineDegreeFive cc : ℝ} (hP14 : p14 D.host.E D.R.r n m ≤ tableLineDegreeFive)
    (hcc : 8100 * Real.pi * n * (m : ℝ) ^ 4 * (I2.dstar (E := D.host.E) m : ℝ) ^ 4 * I2.RR (E := D.host.E) / l.M ≤ cc)
    (k : (U σ).Comp) (x : Frame ((U σ).X k).Ψ D.R.r) (hx : x ∈ ((U σ).X k).dom) :
    ∃ q, Real.exp (-(tableLineDegreeFive * (Formalism.L2.Pj.DF Dw a : ℕ) +
        cc * (2 * (I2.PT.f D.host.E : ℝ) / (I2.PT.rd D.host.E ^ 2 * ((U σ).X k).la1 x ^ 2)) +
        ((Formalism.L2.Pj.DF Dw a : ℕ) + (D.R.f * D.R.r * n : ℕ)) * Real.log l.M)) ≤
      Real.exp (-(((Formalism.L2.Pj.DF Dw a : ℕ) : ℝ) / 2) * Real.log (Real.pi * (2 * xiR D))) *
        ptN (laU (U σ) a n) (rdU (U σ) (g q)) ⟨k, x⟩ := by sorry
