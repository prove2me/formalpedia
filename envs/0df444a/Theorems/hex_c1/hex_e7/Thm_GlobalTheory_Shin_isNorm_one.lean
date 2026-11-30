-- Prove2me | Theorems.hex_c1.hex_e7.Thm_GlobalTheory_Shin_isNorm_one
-- name    : GlobalTheory.Shin.isNorm_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:49:22.472805+00:00
-- url     : https://prove2.me/theorems/c1e73d92-294b-5a45-bda7-68172dee4605
-- title:
--   Shin: is Norm one
-- statement:
--   The Shin construction uses the is Norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L253-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L253-L262

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical

theorem GlobalTheory.Shin.isNorm_one {F F' : Type} [Field F] [Field F'] [Algebra F F'] (s : F' ≃ₐ[F] F') (n : ℕ) :
    IsNorm s (1 : GL (Fin n) F') (1 : GL (Fin n) F) := by sorry
