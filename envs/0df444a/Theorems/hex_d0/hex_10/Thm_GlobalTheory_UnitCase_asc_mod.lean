-- Prove2me | Theorems.hex_d0.hex_10.Thm_GlobalTheory_UnitCase_asc_mod
-- name    : GlobalTheory.UnitCase.asc_mod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:38:49.791821+00:00
-- url     : https://prove2.me/theorems/d010a107-bc97-449a-a4e9-14f05943630c
-- title:
--   Unit Case: asc mod
-- statement:
--   The Unit Case construction uses the asc mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LeWeightOfCoeffPow.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LeWeightOfCoeffPow.lean#L98-L104

import Mathlib
import Definitions.hex_58.hex_f4.Def_Formalism_DropLevelBounds_Statement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WtAddSingle
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LeWeightOfCoeffPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UnitaryBoundIntegral Formalism.IncomingBounds ReciprocityTheory.PGsh
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UnitCase
variable {C : Type} [Field C] {σ κ : Type}

theorem GlobalTheory.UnitCase.asc_mod (l b k : ℕ) :
    (((l * b + 1).ascFactorial k : ℕ) : ZMod l) = (k.factorial : ZMod l) := by sorry
