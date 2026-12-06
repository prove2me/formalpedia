-- Prove2me | Theorems.hex_7a.hex_d4.Thm_GlobalTheory_Mem_Top_TupTieW_tupTied_of_muIsW
-- name    : GlobalTheory.Mem.Top.TupTieW.tupTied_of_muIsW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:04:22.160532+00:00
-- url     : https://prove2.me/theorems/7ad40a2e-273d-58a5-b0ed-1f888e1a9265
-- title:
--   Tup Tie W: tup Tied of mu Is W
-- statement:
--   The Tup Tie W construction uses the tup Tied of mu Is W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupTiedOfMuIsW.lean#L14-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupTiedOfMuIsW.lean#L14-L44

import Mathlib
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TupTieW

theorem GlobalTheory.Mem.Top.TupTieW.tupTied_of_muIsW : ∀ (X : Stages) (f : Fr X.B.toPre) (T : TwDat X.B) (Wt : Set X.B.places.Pl) (xi : X.C.Tup → HChar X.B.host.E), V4.MuIsW X f T Wt xi → (∀ w, X.toD7.what₂.muAt w ≠ X.toD7.what₂.mu0 ↔ w ∈ Wt) ∧ Wt.Finite ∧ (∀ w ∈ Wt, X.B.places.conj w ∈ Wt) ∧ ∀ nch : NChoice X.toD7, (∀ w ∈ Wt, nch.Q w = T.Q w) → ∃ tp : TupTied X.toD7 (Fr.at X f) nch, tp.xi = xi ∧ tp.psi = T.psi := by sorry
