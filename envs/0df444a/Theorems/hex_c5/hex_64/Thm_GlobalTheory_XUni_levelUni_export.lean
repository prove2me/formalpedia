-- Prove2me | Theorems.hex_c5.hex_64.Thm_GlobalTheory_XUni_levelUni_export
-- name    : GlobalTheory.XUni.levelUni_export
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:02:59.129572+00:00
-- url     : https://prove2.me/theorems/c5647d39-6f61-5fc6-998c-0fa174d70764
-- title:
--   XUni: level Uni export
-- statement:
--   The XUni construction uses the level Uni export property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceOfAdmissibleTwist.lean#L29-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceOfAdmissibleTwist.lean#L29-L94

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesInjective
import Definitions.hex_87.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceEqOfCmFieldPlaceEqStatement
import Definitions.hex_0b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddCharCompletionOfResidueAddCharStatement
import Definitions.hex_cf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalDatumCharactersNeOneAtFixedElementResiduStatement
import Definitions.hex_56.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAddCharZmodEqOfNeOneStatement
import Definitions.hex_4b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleFiniteOrderPartUnramifiedAtTypePrimeStatement
import Definitions.hex_78.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlacesSameRealPlaceNatCastMemStatement
import Definitions.hex_51.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorNotMemTwistPlaceStatement
import Definitions.hex_f4.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemLevelIffUnipotentAtTypePlaceStatement
import Definitions.hex_0d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterEqLocalFactorAtTypePlaceStatement
import Definitions.hex_e1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexTypePlaceCharacterEqSuperdiagAddCharMulLo
import Definitions.hex_d8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompAtBaseCharacterMulUnramifiedEqTypeCharacterStatement
import Definitions.hex_70.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceOfAdmissibleTwist
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_5e.hex_38.Thm_GlobalTheory_Triple_Reading_Induces_resChar
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.XUni

theorem GlobalTheory.XUni.levelUni_export : PrN → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, AllSt fun _ B _ T w P x => ∀ (l : StrictHenselianAcyclic hL x) (v : B.places.Pl) (i : (Dof x).ntw.Tw) (b : Bool) (ψ : G (Dof x).host.E (Dof x).nd.Om →* ((Dof x).ntw.Ok i (T.k v))ˣ) (hA : NX.AdmTw (Dof x) i (T.k v) (QOf P v) ψ) (j : Fin (Dof x).R.m), TwistedAt (Dof x) v → (Dof x).ntw.l i = B.places.resChar v → IntegralHeckeForms.TwOK i (T.k v) (QOf P v) ψ → ∀ kk u (s : SplitPlace (Dof x).host.E), s.w = (Dof x).naut.plGw kk u → ∃ (ψ₀ : AddChar (s.v.adicCompletion (maximalRealSubfield (Dof x).host.E)) ℂ) (ξ : (s.v.adicCompletion (maximalRealSubfield (Dof x).host.E))ˣ →* ℂˣ), NG.IsPsi0 s ψ₀ ∧ NG.IsCompAt (eta (D := Dof x) (cfOf x) w.I.xi v j) s ξ ∧ ∀ e, SideRead i b (T.k v) e → NG.LevelUni (cell (D := Dof x) l.b.Bs.exp b hA j).J (cx e (cell (D := Dof x) l.b.Bs.exp b hA j).χ) s (Dof x).R.r ψ₀ ξ := by sorry
