-- Prove2me | Theorems.hex_a3.hex_e2.Thm_P2M_GlobalTheory_T_exists_hwOf_fonOf_cmpOf__598e532f2864
-- name    : P2M_GlobalTheory_T_exists_hwOf_fonOf_cmpOf__598e532f2864
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:54.879028+00:00
-- url     : https://prove2.me/theorems/a3e23b0b-538a-5a15-be44-e6e9588d65dc
-- title:
--   P2 M Global Theory T exists hw Of fon Of cmp Of  598e532f2864: P2 M Global Theory T exists hw Of fon Of cmp Of  598e532f2864
-- statement:
--   The P2 M Global Theory T exists hw Of fon Of cmp Of  598e532f2864 construction uses the P2 M Global Theory T exists hw Of fon Of cmp Of  598e532f2864 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHwOfFonOfCmpOfStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHwOfFonOfCmpOfStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwOfFonOfCmpOf
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_72.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwOfFonOfCmpOfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_hwOf_fonOf_cmpOf__598e532f2864 : ∀ (L : LocTheory) (A : ∀ (l : ℕ) [Fact l.Prime], LocAinf l (L l)), (∀ (l : ℕ) [Fact l.Prime], LocTied l (L l) (A l)) → (∀ (l : ℕ) [Fact l.Prime], WachEx (A l)) → ∃ (H : HWOf L) (F : FonOf L A H), Nonempty (CmpOf L A H F) := by sorry

alias «GlobalTheory».«T».«exists_hwOf_fonOf_cmpOf'» := P2M_GlobalTheory_T_exists_hwOf_fonOf_cmpOf__598e532f2864
