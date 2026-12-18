-- Prove2me | Theorems.hex_90.hex_c1.Thm_GlobalTheory_XPara_paraShape_export
-- name    : GlobalTheory.XPara.paraShape_export
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:06:41.301501+00:00
-- url     : https://prove2.me/theorems/90c17998-d82d-5f8f-8b29-760424a4d119
-- title:
--   XPara: para Shape export
-- statement:
--   The XPara construction uses the para Shape export property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideReadHeckeOfAdmissibleTwist.lean#L25-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideReadHeckeOfAdmissibleTwist.lean#L25-L49

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponent
import Definitions.hex_84.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QPlacesOfAdmissibleTwistStatement
import Definitions.hex_17.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellPlacesOfAdmissibleTwistStatement
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellPlacesMembershipTwistStatement
import Definitions.hex_a6.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellQPlacesOfAdmissibleTwistStatement
import Definitions.hex_a1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHeckeOfSideReadStatement
import Definitions.hex_49.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHeckeOfSideReadCellStatement
import Definitions.hex_89.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelByPlacesParahoricAtConductorPlaceTameCharacStatement
import Definitions.hex_f4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideReadHeckeOfAdmissibleTwist
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_5e.hex_38.Thm_GlobalTheory_Triple_Reading_Induces_resChar
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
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
open GlobalTheory GlobalTheory.XPara

theorem GlobalTheory.XPara.paraShape_export : PrN → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, AllSt fun _ B _ T w P x => ∀ (l : StrictHenselianAcyclic hL x) (v : B.places.Pl) (i : (Dof x).ntw.Tw) (b : Bool) (ψ : G (Dof x).host.E (Dof x).nd.Om →* ((Dof x).ntw.Ok i (T.k v))ˣ) (hA : NX.AdmTw (Dof x) i (T.k v) (QOf P v) ψ) (j : Fin (Dof x).R.m), TwistedAt (Dof x) v → (Dof x).ntw.l i = B.places.resChar v → IntegralHeckeForms.TwOK i (T.k v) (QOf P v) ψ → ∀ e, SideRead i b (T.k v) e → ReadsHecke e ψ (T.psi v) → ParaShape (Dof x) (eta (D := Dof x) (cfOf x) w.I.xi v j) (cell (D := Dof x) l.b.Bs.exp b hA j).J (cx e (cell (D := Dof x) l.b.Bs.exp b hA j).χ) := by sorry
