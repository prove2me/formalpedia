-- Prove2me | Theorems.hex_5f.hex_b1.Thm_GlobalTheory_BlockValue_Lead_mul
-- name    : GlobalTheory.BlockValue.Lead.mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T00:50:18.410873+00:00
-- url     : https://prove2.me/theorems/5fb171bd-323a-4eb1-9e22-0aba36552f33
-- title:
--   Lead: mul
-- statement:
--   The Lead construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockValueOnRowsEq.lean#L68-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockValueOnRowsEq.lean#L68-L102

import Mathlib
import Definitions.hex_60.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_BiadditiveInSingleVariables
import Definitions.hex_6a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DetPowDiagonalRowsBlockJetRestrict
import Definitions.hex_8a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockValueOnRowsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.BlockValue
variable {C : Type} [Field C] {σ κ : Type}

theorem GlobalTheory.BlockValue.Lead.mul {π : σ → κ} {d e : σ →₀ ℕ} {f g : MvPowerSeries σ C} (hf : Lead π d f)
    (hg : Lead π e g) : Lead π (d + e) (f * g) := by sorry
