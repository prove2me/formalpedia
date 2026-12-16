-- Prove2me | Theorems.hex_a5.hex_5a.Thm_GlobalTheory_KJInf_CoreG_thC_const_mul
-- name    : GlobalTheory.KJInf.CoreG.thC_const_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:39:59.733808+00:00
-- url     : https://prove2.me/theorems/a55a5993-dea3-59f8-a701-698698db3fd7
-- title:
--   Core G: th C const mul
-- statement:
--   The Core G construction uses the th C const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaKernelSplitPlacesEqJetClassicalTheta.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaKernelSplitPlacesEqJetClassicalTheta.lean#L32-L40

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_54.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteCommCreation
import Definitions.hex_ba.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianTwistedRealReadingEntireAndInjective
import Definitions.hex_93.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntSubIsLattice
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedWeilVacuumEqVacuumOfMovedLattices
import Definitions.hex_e6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DatumReadingSplitPlacesEqClassicalThetaStatement
import Definitions.hex_8c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetCConstMul
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelSplitPlacesEqJetClassicalTheta
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.KJInf GlobalTheory.KJInf.CoreG

theorem GlobalTheory.KJInf.CoreG.thC_const_mul (D : D7) {a b : ℕ} (δ : ℂ) (sc : ℝ) (SS : Finset (Formalism.L2.DIV.Pl D.host.E))
    (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)) (c : ℕ)
    (Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ) (κ : ℂ) (E : VCx D.what₂.Tau a b → ℂ) :
    thC (tauE D) δ D.host.d sc (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) SS N N' c Ξ (fun z => κ * E z) =
      fun z => κ * thC (tauE D) δ D.host.d sc (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) SS N N' c Ξ E z := by sorry
