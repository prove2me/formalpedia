-- Prove2me | Theorems.hex_91.hex_f9.Thm_GlobalTheory_AdForm_MovedLaw_chr_root_eq_prod
-- name    : GlobalTheory.AdForm.MovedLaw.chr_root_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:46:21.63015+00:00
-- url     : https://prove2.me/theorems/91f9a5aa-0802-5155-9f08-4def6069b3ba
-- title:
--   Moved Law: chr root eq prod
-- statement:
--   The Moved Law construction uses the chr root eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDatumLawBetweenBasePointsMovedPoints.lean#L190-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDatumLawBetweenBasePointsMovedPoints.lean#L190-L221

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_66.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainMoveCharactersEqRhoUpToBase
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesPreimageUnderLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedCompAtDetIdl
import Definitions.hex_45.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumLawBetweenBasePointsMovedPoints
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.MovedLaw
open Formalism.L2.DIV Formalism.L2.Col
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
variable {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι} {Ch : ℕ → Type} {A : TwDat I l Z u a Ch}
set_option maxHeartbeats 1000000

theorem GlobalTheory.AdForm.MovedLaw.chr_root_eq_prod (hI : I.Ok) (hA : A.Is) (j : Fin B.R.m) (k : ℕ) (hk : k ≤ B.R.m) (β : Ch k) (κ : A.U k β)
    (κ₀ : TC.GA B (B.R.N k)) (h0 : finM _ (rankN (I.rec7 l Z) k hk) κ.1 = κ₀.1) (x : (AE (I.rec7 l Z))ˣ) (hx : IsDetRoot _ κ.1 x)
    (g : (I.stp u a k).G (A.b0 k β)) (hg : (I.stp u a k).gam (A.b0 k β) g = 1)
    (hq : TC.PtOf (κ₀ * A.kb k β) ((I.stp u a k).act (A.b0 k β) g (A.p0 k β)).1.1)
    (t : GLQ B.fields.E (B.R.N k) (rowSG (B.primes X) I.sel (I.tup a)))
    (ht : ∀ P, frsF I.sel (I.tup a) ((I.stp u a k).act (A.b0 k β) g (A.p0 k β)).1.1 P =
      g.1.1 * (frsF I.sel (I.tup a) (A.p0 k β).1.1 P * (t P).1)) :
    (A.chr ((j : ℕ) + 1) x : ℂ)⁻¹ = B.embLL (∏ P : rowSG (B.primes X) I.sel (I.tup a),
      rhoS (R := B.R) I.Ch I.sel (I.tup a) j.1 P ((LinearEquiv.det (t P).1 : B.fields.Eˣ) : B.fields.E)) := by sorry
