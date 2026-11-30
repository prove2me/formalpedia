-- Prove2me | Theorems.hex_55.hex_c8.Thm_P2M_GlobalTheory_Models_SupModel_map_zero__13e92d8cc42a
-- name    : P2M_GlobalTheory_Models_SupModel_map_zero__13e92d8cc42a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:30:22.020597+00:00
-- url     : https://prove2.me/theorems/55c8370a-2ed2-4bc0-a5a3-bcae5a0a3a40
-- title:
--   P2 M Global Theory Models Sup Model map zero  13e92d8cc42a: P2 M Global Theory Models Sup Model map zero  13e92d8cc42a
-- statement:
--   The P2 M Global Theory Models Sup Model map zero  13e92d8cc42a construction uses the P2 M Global Theory Models Sup Model map zero  13e92d8cc42a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelSup.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelSup.lean#L66-L69

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.SupModel
variable {k G : Type} [Field k] [Group G]
variable {l n : ℕ} {R : RingPG k l}

theorem P2M_GlobalTheory_Models_SupModel_map_zero__13e92d8cc42a (F : DFun R n G) {A B : Ob k G} (hA : F.Obj A) (hB : F.Obj B) (i : ZMod n) (x : Vc k A.m) :
    F.map A B 0 i x = 0 := by sorry

alias «GlobalTheory».«Models».«SupModel».«map_zero'» := P2M_GlobalTheory_Models_SupModel_map_zero__13e92d8cc42a
