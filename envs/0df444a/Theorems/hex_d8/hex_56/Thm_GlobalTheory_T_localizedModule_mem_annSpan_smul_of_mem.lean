-- Prove2me | Theorems.hex_d8.hex_56.Thm_GlobalTheory_T_localizedModule_mem_annSpan_smul_of_mem
-- name    : GlobalTheory.T.localizedModule_mem_annSpan_smul_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:13.699995+00:00
-- url     : https://prove2.me/theorems/d8563ad6-0752-53c0-9716-d03b9181426a
-- title:
--   T: localized Module mem ann Span smul of mem
-- statement:
--   The T construction uses the localized Module mem ann Span smul of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedModuleMemAnnSpanSmulTopStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedModuleMemAnnSpanSmulTopStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedModuleMemAnnSpanSmulTop
import Mathlib
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedModuleMemAnnSpanSmulTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localizedModule_mem_annSpan_smul_of_mem : ∀ (D : Type) [CommRing D] (S : Submonoid D) (x : D) (N : Type 1) [AddCommGroup N] [Module D N], (∀ n : N, x • n = 0 → n ∈ Ideal.span {a : D | x * a = 0} • (⊤ : Submodule D N)) → ∀ n : LocalizedModule S N, algebraMap D (Localization S) x • n = 0 → n ∈ Ideal.span {a : Localization S | algebraMap D (Localization S) x * a = 0} • (⊤ : Submodule (Localization S) (LocalizedModule S N)) := by sorry
