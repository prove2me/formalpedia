-- Prove2me | Theorems.hex_a3.hex_c2.Thm_GlobalTheory_UnitCase_mfact_smul
-- name    : GlobalTheory.UnitCase.mfact_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T00:40:18.58627+00:00
-- url     : https://prove2.me/theorems/a3c2cf07-fb5a-404f-8375-6d2f1a7d83ae
-- title:
--   Unit Case: mfact smul
-- statement:
--   The Unit Case construction uses the mfact smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LeWeightOfCoeffPow.lean#L144-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LeWeightOfCoeffPow.lean#L144-L152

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

theorem GlobalTheory.UnitCase.mfact_smul [Fintype κ] {l : ℕ} (hl : l.Prime) (β : κ →₀ ℕ) :
    ∃ w : ℤ, (mfact (l • β) : ℤ) = (-(l : ℤ)) ^ (∑ j, β j) * w ∧
      (w : ZMod l) = (mfact β : ZMod l) := by sorry
