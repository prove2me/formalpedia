-- Prove2me | Theorems.hex_57.hex_e4.Thm_GlobalTheory_lagrangianDoublingMap_injective
-- name    : GlobalTheory.lagrangianDoublingMap_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:53.008297+00:00
-- url     : https://prove2.me/theorems/57e45360-9a23-5089-af35-562007e83d5a
-- title:
--   Global Theory: lagrangian Doubling Map injective
-- statement:
--   The Global Theory construction uses the lagrangian Doubling Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianDirectSumExists.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianDirectSumExists.lean#L17-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_81.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDirectSumExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.lagrangianDoublingMap_injective (F : Type) [Field F] (κ : Type) :
    Function.Injective (lagrangianDoublingMap F κ) := by sorry
