-- Prove2me | Theorems.hex_85.hex_20.Thm_P2M_GlobalTheory_T_exists_mem_fractionalIdeal_primitive_local_generator__b8679de38352
-- name    : P2M_GlobalTheory_T_exists_mem_fractionalIdeal_primitive_local_generator__b8679de38352
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:33:56.094921+00:00
-- url     : https://prove2.me/theorems/852078b1-49b1-4eb0-b6cf-e24851ecaa9b
-- title:
--   P2 M Global Theory T exists mem fractional Ideal primitive local generator  b8679de38352: P2 M Global Theory T exists mem fractional Ideal primitive local generator  b8679de38352
-- statement:
--   The P2 M Global Theory T exists mem fractional Ideal primitive local generator  b8679de38352 construction uses the P2 M Global Theory T exists mem fractional Ideal primitive local generator  b8679de38352 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealPrimitiveLocalGeneratorAStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealPrimitiveLocalGeneratorAStatement.lean#L5-L6

import Mathlib
import Definitions.hex_28.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealPrimitiveLocalGeneratorA
import Definitions.hex_5c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealPrimitiveLocalGeneratorAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_mem_fractionalIdeal_primitive_local_generator__b8679de38352 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Module.finrank F E = 2 → ∀ (c : FractionalIdeal (nonZeroDivisors (𝓞 E)) E), c ≠ 0 → ∀ N : 𝓞 E, N ≠ 0 → ∃ a : E, a ∈ c ∧ (∀ Q : Ideal (𝓞 E), Q.IsMaximal → N ∈ Q → a ∉ (Q : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * c) ∧ ∀ p : Ideal (𝓞 F), p.IsMaximal → a ∉ ((Ideal.map (algebraMap (𝓞 F) (𝓞 E)) p : Ideal (𝓞 E)) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * c := by sorry

alias «GlobalTheory».«T».«exists_mem_fractionalIdeal_primitive_local_generator'» := P2M_GlobalTheory_T_exists_mem_fractionalIdeal_primitive_local_generator__b8679de38352
