-- Prove2me | Theorems.hex_98.hex_64.Thm_P2M_GlobalTheory_T_exists_finrank_quotient_span_mod_eq_one__6314db949f9f
-- name    : P2M_GlobalTheory_T_exists_finrank_quotient_span_mod_eq_one__6314db949f9f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:38:31.564201+00:00
-- url     : https://prove2.me/theorems/986419d3-b843-4438-a86c-44567fce5feb
-- title:
--   P2 M Global Theory T exists finrank quotient span mod eq one  6314db949f9f: P2 M Global Theory T exists finrank quotient span mod eq one  6314db949f9f
-- statement:
--   The P2 M Global Theory T exists finrank quotient span mod eq one  6314db949f9f construction uses the P2 M Global Theory T exists finrank quotient span mod eq one  6314db949f9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinrankQuotientSpanModEqOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinrankQuotientSpanModEqOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_39.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOne
import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_0d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_finrank_quotient_span_mod_eq_one__6314db949f9f : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (N : ℕ), 1 ≤ N → ∃ f : A, f ≠ 0 ∧ Module.finrank k (A ⧸ Ideal.span {f}) % N = 1 % N := by sorry

alias «GlobalTheory».«T».«exists_finrank_quotient_span_mod_eq_one'» := P2M_GlobalTheory_T_exists_finrank_quotient_span_mod_eq_one__6314db949f9f
