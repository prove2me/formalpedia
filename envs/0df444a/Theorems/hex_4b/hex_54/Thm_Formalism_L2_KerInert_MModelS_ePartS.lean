-- Prove2me | Theorems.hex_4b.hex_54.Thm_Formalism_L2_KerInert_MModelS_ePartS
-- name    : Formalism.L2.KerInert.MModelS.ePartS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:24:28.177965+00:00
-- url     : https://prove2.me/theorems/4b541303-d9b5-568a-9f9a-dc2badc0e792
-- title:
--   MModel S: e Part S
-- statement:
--   The MModel S construction uses the e Part S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMModelS.lean#L24-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMModelS.lean#L24-L128

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_b3.hex_2c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModel
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_0a.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
import Theorems.hex_42.hex_28.Thm_Formalism_L2_KerInert_MModel_X_mul_shift
import Theorems.hex_07.hex_04.Thm_Formalism_L2_KerInert_MModel_param
import Theorems.hex_dc.hex_f3.Thm_Formalism_L2_KerInert_MModel_scaleVC_smul
import Theorems.hex_2f.hex_ae.Thm_Formalism_L2_KerInert_MModel_sig_at
import Theorems.hex_88.hex_ae.Thm_Formalism_L2_KerInert_ModelP_X_mul_shift
import Theorems.hex_63.hex_63.Thm_Formalism_L2_Th1_B_constantCoeff_fExp
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MModelS
open PowerSeries
open Formalism.L2.Th1.A (shortW logSer expSer wpReg)
open Formalism.L2.KerInert.MModel (scaleVC scaleVC_smul param sig_at X_mul_shift)
variable {p : ℕ} [Fact p.Prime]
open Formalism.L2.Th1.B (fExp fExp_add constantCoeff_fExp)

theorem Formalism.L2.KerInert.MModelS.ePartS (h5 : 5 ≤ p) (g2 g3 ε s2 a : ℂ_[p]) (hε0 : ε ≠ 0) (ha0 : a ≠ 0) (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p])
    (Λ : AddSubgroup ℂ) (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])
    (hsg : Formalism.MainNotions.TaylorLogMetric.sgSer lam Λ =
      Formalism.L2.Th1.B.sgStar ((a * ε) ^ 2 * s2) (Formalism.L2.Th1.F.pOf ((a * ε) ^ 4 * g2) ((a * ε) ^ 6 * g3)))
    (hu1 : ‖((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * a‖ = 1) (h : PowerSeries ℂ_[p]) (hh0 : constantCoeff h = 0)
    (hhI : ∀ n, ‖coeff n h‖ ≤ 1)
    (hlog : PowerSeries.C (((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) *
      (Formalism.MainNotions.TaylorLogMetric.flog (C • Formalism.MainNotions.TaylorLogMetric.wModel lam Λ) wq).subst h = PowerSeries.C a⁻¹ * Formalism.InvariantFactorPaths.G7.lgF ℂ_[p] p) :
    ∃ Uu : PowerSeries ℂ_[p], (∀ n, Formalism.MainNotions.TaylorLogMetric.IsIntP (coeff n Uu)) ∧
      (Formalism.MainNotions.TaylorLogMetric.ePhi1 lam Λ C wq)⁻¹.subst h = Uu * fExp (ι := Unit) (Formalism.L2.Th1.D.phFF p g2 g3 s2 ε) := by sorry
