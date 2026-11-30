-- Prove2me | Theorems.hex_a0.hex_45.Thm_P2M_GlobalTheory_K5_IntFrac_mem_adjoin_inv_of_isIntegral__6e39401d6f21
-- name    : P2M_GlobalTheory_K5_IntFrac_mem_adjoin_inv_of_isIntegral__6e39401d6f21
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:44.146017+00:00
-- url     : https://prove2.me/theorems/a0452b6d-7f49-59a3-b340-0270fd02df1b
-- title:
--   P2 M Global Theory K5 Int Frac mem adjoin inv of is Integral  6e39401d6f21: P2 M Global Theory K5 Int Frac mem adjoin inv of is Integral  6e39401d6f21
-- statement:
--   The P2 M Global Theory K5 Int Frac mem adjoin inv of is Integral  6e39401d6f21 construction uses the P2 M Global Theory K5 Int Frac mem adjoin inv of is Integral  6e39401d6f21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivMemSubalgebraOfValuationLeOneOfUniformizer.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivMemSubalgebraOfValuationLeOneOfUniformizer.lean#L7-L37

import Mathlib
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.IntFrac
open Polynomial

theorem P2M_GlobalTheory_K5_IntFrac_mem_adjoin_inv_of_isIntegral__6e39401d6f21 {R K : Type*} [CommRing R] [Field K] [Algebra R K] {z : K}
    (hz : z ≠ 0) (hi : IsIntegral R z) : z ∈ Algebra.adjoin R {z⁻¹} := by sorry

alias «GlobalTheory».«K5».«IntFrac».«mem_adjoin_inv_of_isIntegral'» := P2M_GlobalTheory_K5_IntFrac_mem_adjoin_inv_of_isIntegral__6e39401d6f21
