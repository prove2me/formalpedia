-- Prove2me | Theorems.hex_c4.hex_0d.Thm_GlobalTheory_AdForm_KerVal_kernel_classSum
-- name    : GlobalTheory.AdForm.KerVal.kernel_classSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T14:25:02.52719+00:00
-- url     : https://prove2.me/theorems/c40d2459-b324-5ae1-9b92-f6738b43e785
-- title:
--   Ker Val: kernel class Sum
-- statement:
--   The Ker Val construction uses the kernel class Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueChainKernelEqClassSumJets.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueChainKernelEqClassSumJets.lean#L77-L84

import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_87.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueChainKernelEqClassSumJets
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.KerVal

theorem GlobalTheory.AdForm.KerVal.kernel_classSum : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (Ch : ℕ → Type) (A : TwDat I l Z u a Ch), A.Is → ∀ (i : ℕ) (hi : i + 1 ≤ B.R.m) (hab : B.R.N i ≤ B.R.N (i + 1)) (φ : ColT I l u a i) (Fc : (I.chain l u a).cls i → PY (I.rec7 l Z).what₂.Tau (B.R.N i)), (∀ c y, φ c y = evalAt y.1 (Fc c) * ∏ τ, (y.1 τ).det ^ (-(I.chain l u a).sSharp i τ)) → ∀ c' y', (I.chain l u a).K i φ c' y' = ∑ᶠ c, ((Nat.card ((I.chain l u a).stab i c) : ℕ) : ℂ)⁻¹ * A.abelian₂ i c c' (subY hab y'.1 (Fc c)) * ∏ τ, (y'.1 τ).det ^ (-(I.chain l u a).sDiv i τ) := by sorry
