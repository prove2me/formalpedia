-- Prove2me | Theorems.hex_a5.hex_60.Thm_P2M_GlobalTheory_Core_Mi_PerCmp_hyp_e_i__a0f2ad14cb35
-- name    : P2M_GlobalTheory_Core_Mi_PerCmp_hyp_e_i__a0f2ad14cb35
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:15:54.078807+00:00
-- url     : https://prove2.me/theorems/a560f128-5652-561c-ac97-dc9b9b249efb
-- title:
--   P2 M Global Theory Core Mi Per Cmp hyp e i  a0f2ad14cb35: P2 M Global Theory Core Mi Per Cmp hyp e i  a0f2ad14cb35
-- statement:
--   The P2 M Global Theory Core Mi Per Cmp hyp e i  a0f2ad14cb35 construction uses the P2 M Global Theory Core Mi Per Cmp hyp e i  a0f2ad14cb35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ErrorExponentStatement.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ErrorExponentStatement.lean#L53-L56

import Mathlib
import Definitions.hex_33.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_ConjugacyTypeUnfolding
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ThetaIdentityOfMapsAll
import Definitions.hex_7f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CexpTwoPiINegInvNatSmulAddStar
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemFlagUnipotentRadicalIffSecondModel
import Definitions.hex_76.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RangeBesselAnisotropicEmbeddingEqSecondModelSubg
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramEqOfInst
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StarEqHostConj
import Definitions.hex_dd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthDec
import Definitions.hex_36.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslateToSecondModelCuspFormMapValueAutomorphi
import Definitions.hex_b3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslationInvariant
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_f6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrorExponentStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.MixPer GlobalTheory.MixModel MeasureTheory
  GlobalTheory.Core.Mi GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyTypeUnfolding Formalism.L2.SG.InstExistsPf Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Matrix
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.PerCmp
variable {D : D7} {X : HidaSetting.HidaSetting D} {h : X.B.I = instOf D} {u : D.what₂.Word}
  {V₀ A L : HSp D} {d : HypDec (D.sp.Y 0) V₀ D.R.rS} {o : OrthDec V₀ A L}
  {ζ : Fin L.rank → D.host.E} {lam : D.host.E}

theorem P2M_GlobalTheory_Core_Mi_PerCmp_hyp_e_i__a0f2ad14cb35 {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) :
    d.e.conjTranspose * HSpace.gram S * d.i₀ = 0 := by sorry

alias «GlobalTheory».«Core».«Mi».«PerCmp».«hyp_e_i₀» := P2M_GlobalTheory_Core_Mi_PerCmp_hyp_e_i__a0f2ad14cb35
