-- Prove2me | Theorems.hex_9f.hex_9d.Thm_GlobalTheory_NormDictEx_Jets_xiN_differentiable
-- name    : GlobalTheory.NormDictEx.Jets.xiN_differentiable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:22:51.105161+00:00
-- url     : https://prove2.me/theorems/9f9d9352-d653-5bd6-bc75-591a1496d296
-- title:
--   Jets: xi N differentiable
-- statement:
--   The Jets construction uses the xi N differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockMinorPolZero.lean#L25-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockMinorPolZero.lean#L25-L105

import Mathlib
import Definitions.hex_f6.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdEmb
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_ba.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianTwistedRealReadingEntireAndInjective
import Definitions.hex_34.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMonomialAtOriginGaussianEntireOrthonormal
import Definitions.hex_84.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsUnitVacuumEqScaledThetaJets
import Definitions.hex_02.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorPolIsHomogeneous
import Definitions.hex_76.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMinorPolZero
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_87.hex_30.Thm_GlobalTheory_AdForm_VacRead_xiN_differentiable
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormDictEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormDictEx GlobalTheory.NormDictEx.Jets
open Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.AdForm GlobalTheory.AdForm.VacRead GlobalTheory.FockCompare GlobalTheory.MixPer GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Core.Rk
variable {D : D7}

theorem GlobalTheory.NormDictEx.Jets.xiN_differentiable (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (δ : ℂ) (sc : ℝ)
    (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hgS : S.gram = 1) (hgT : T.gram = 1) (hδ : δ ≠ 0)
    (hsc : sc * ‖δ‖ ^ 2 = 2 * Formalism.L2.Pj.xiR D) (f : WO S T → ℂ) (hf1 : IsThetaFunO ψ S T f)
    (hf2 : ∀ τ, IsFockVacAt (heisO ψ S T) θ τ (cplxO 1 1) f) :
    Differentiable ℂ (xiN θ S T rfl rfl δ sc f) := by sorry
