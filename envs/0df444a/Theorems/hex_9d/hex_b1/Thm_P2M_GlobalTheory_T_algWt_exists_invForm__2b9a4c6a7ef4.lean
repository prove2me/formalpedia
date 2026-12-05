-- Prove2me | Theorems.hex_9d.hex_b1.Thm_P2M_GlobalTheory_T_algWt_exists_invForm__2b9a4c6a7ef4
-- name    : P2M_GlobalTheory_T_algWt_exists_invForm__2b9a4c6a7ef4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:04.629002+00:00
-- url     : https://prove2.me/theorems/9db1f02a-6da2-5ffe-b4fd-acfb4bafcbd8
-- title:
--   P2 M Global Theory T alg Wt exists inv Form  2b9a4c6a7ef4: P2 M Global Theory T alg Wt exists inv Form  2b9a4c6a7ef4
-- statement:
--   The P2 M Global Theory T alg Wt exists inv Form  2b9a4c6a7ef4 construction uses the P2 M Global Theory T alg Wt exists inv Form  2b9a4c6a7ef4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgWtExistsInvFormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgWtExistsInvFormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f7.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvForm
import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_algWt_exists_invForm__2b9a4c6a7ef4 : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : Formalism.L2.NG.AlgWt L n), ∃ β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ, GlobalTheory.CoefDuty.IsInvForm a β := by sorry

alias «GlobalTheory».«T».«algWt_exists_invForm'» := P2M_GlobalTheory_T_algWt_exists_invForm__2b9a4c6a7ef4
