-- Prove2me | Theorems.hex_8d.hex_45.Thm_GlobalTheory_AdForm_TwDat_rho_eq
-- name    : GlobalTheory.AdForm.TwDat.rho_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:21:36.617377+00:00
-- url     : https://prove2.me/theorems/8d45f9f7-a4d8-5efd-a118-e9379c80d585
-- title:
--   Tw Dat: rho eq
-- statement:
--   The Tw Dat construction uses the rho eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainMoveCharactersEqRhoUpToBase.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainMoveCharactersEqRhoUpToBase.lean#L58-L70

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_0c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdeleEquivFin
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetMulConjDet
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TildeQDetPtEqChiId
import Definitions.hex_c2.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsDetRootFinPartOne
import Definitions.hex_cf.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIffOfCarries
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_66.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainMoveCharactersEqRhoUpToBase
import Theorems.hex_97.hex_9e.Thm_Formalism_FourierDecayAlt_P_B6_rho_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e7.hex_60.Thm_Formalism_FourierDecayAlt_P_Mx3_rho_eq
import Theorems.hex_4a.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx4_rho_eq
import Theorems.hex_f4.hex_59.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_rho_eq
import Theorems.hex_73.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_rho_eq
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_98.hex_af.Thm_Formalism_FourierDecayAlt_P_SandwichRhoAction_rho_eq
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Indef_IndefRows_detId
import Theorems.hex_6d.hex_63.Thm_Formalism_MainNotions_BridgeLemma_rho_eq
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_d4.hex_44.Thm_GlobalTheory_ThetaInter_rho_eq
import Theorems.hex_09.hex_16.Thm_PI_StabPairs_Conv_rho_eq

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
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.TwDat

theorem GlobalTheory.AdForm.TwDat.rho_eq {B : Base} {X : PreX B.toPre} (I : TC B X) (hI : I.Ok) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i + 1 ≤ B.R.m)
    (c : (I.stp u a i).Cl) : (I.chIn u a).rho i c =
      ((tildeQ B.host I.SQ (I.C.mu0 ⟨i, hi⟩ * I.xi a) (detPt B.host I.SQ ((I.stp u a i).rep c).1.1) : ℂˣ) : ℂ)⁻¹ *
        chiId I.C.chiPsi (Th.detId B.host (Th.stdL B.host (B.R.N i)) ((I.stp u a i).rep c).1.1.deco.1.N) ^
          (-((B.R.N (i + 1) / 2 : ℕ) : ℤ)) := by sorry
