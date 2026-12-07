-- Prove2me | Theorems.hex_ae.hex_c7.Thm_P2M_GlobalTheory_T_isForm_dbar__ac7aac1baf74
-- name    : P2M_GlobalTheory_T_isForm_dbar__ac7aac1baf74
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:28:02.932506+00:00
-- url     : https://prove2.me/theorems/aec7e8da-9d76-5181-9c6d-976525c935f7
-- title:
--   P2 M Global Theory T is Form dbar  ac7aac1baf74: P2 M Global Theory T is Form dbar  ac7aac1baf74
-- statement:
--   The P2 M Global Theory T is Form dbar  ac7aac1baf74 construction uses the P2 M Global Theory T is Form dbar  ac7aac1baf74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormDbarStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormDbarStatement.lean#L9-L10

import Mathlib
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormDbar
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormDbarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isForm_dbar__ac7aac1baf74 : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α : A.Fld), A.IsForm α → A.IsForm (A.dbar α) := by sorry

alias «GlobalTheory».«T».«isForm_dbar'» := P2M_GlobalTheory_T_isForm_dbar__ac7aac1baf74
