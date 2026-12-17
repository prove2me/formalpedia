-- Prove2me | Theorems.hex_96.hex_7d.Thm_GlobalTheory_RegSW_WeakModel_IsPairRes_eq_zero
-- name    : GlobalTheory.RegSW.WeakModel.IsPairRes.eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:37.421777+00:00
-- url     : https://prove2.me/theorems/967d84d8-c8c2-5ba6-bd1b-426a4c49a29b
-- title:
--   Is Pair Res: eq zero
-- statement:
--   The Is Pair Res construction uses the eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsPairResThetaInt.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsPairResThetaInt.lean#L32-L40

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FirstTermWeak
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ConclusionZero
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_3f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthogonalSumAndHyperbolicSumSpaces
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_6e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsPairResThetaInt
import Theorems.hex_da.hex_d7.Thm_Formalism_BranchingDeterminantCap_BsForm_eq_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3d.hex_37.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_eq_zero
import Theorems.hex_e9.hex_89.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_eq_zero
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_Col_IsFrameMod_eq_zero
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_OrthSumSp_hypSp_sigOK
import Theorems.hex_45.hex_a7.Thm_GlobalTheory_OrthSumSp_posSp_sigOK
import Theorems.hex_d9.hex_1a.Thm_GlobalTheory_ThetaConj_CjF_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.OrthSumSp (posSp hypSp hypSumDec posSp_sigOK hypSp_sigOK)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSW GlobalTheory.RegSW.WeakModel
variable {D : D7}

theorem GlobalTheory.RegSW.WeakModel.IsPairRes.eq_zero {S T' : HSp D} {ω' : GA D S × GA D T' →* Module.End ℂ (WO S T' → ℂ)} {m : Measure (GA D T')}
    {Ψ : WO S T' → ℂ} {B : GA D S → ℂ} (h : IsPairRes ω' m Ψ B) {g : GA D S} (h0 : ∀ x, thetaKO ω' g x Ψ = 0) : B g = 0 := by sorry
