-- Prove2me | Theorems.hex_69.hex_93.Thm_GlobalTheory_Mem_Col2_ChiFinTop_chi_top_root_rat
-- name    : GlobalTheory.Mem.Col2.ChiFinTop.chi_top_root_rat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:26:37.5978+00:00
-- url     : https://prove2.me/theorems/69935a03-b2e2-5856-8bfa-2004b9a634e0
-- title:
--   Chi Fin Top: chi top root rat
-- statement:
--   The Chi Fin Top construction uses the chi top root rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsPtOfOfMem.lean#L36-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsPtOfOfMem.lean#L36-L79

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_25.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChiFinTop
open GlobalTheory.Mem.Col2.PtExist

theorem GlobalTheory.Mem.Col2.ChiFinTop.chi_top_root_rat : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (K : ClsTied (D := (I.rec7 l Z)) u B.R.m le_rfl), (∃ k, I.Reads u I.mu0 B.R.m (fun _ => ()) (fun _ => K.lev.Lb) (fun _ => K.lev.U) (fun _ => K.lev.chi) (fun c => (K.y c).1) (fun c s => (K.stabI c s).1) k) → ∃ n : ℕ, 0 < n ∧ ∀ x : K.lev.U, ((K.lev.chi x : ℂˣ) : ℂ) ^ n = 1 ∧ ∃ r : B.LL, B.embLL r = ((K.lev.chi x : ℂˣ) : ℂ) := by sorry
