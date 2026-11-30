-- Prove2me | Theorems.hex_93.hex_ec.Thm_GlobalTheory_ResiduePowerFixed_exists_primitive
-- name    : GlobalTheory.ResiduePowerFixed.exists_primitive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:16.28991+00:00
-- url     : https://prove2.me/theorems/93ece9b3-a8e5-48a5-8ed3-9a5a37803597
-- title:
--   Residue Power Fixed: exists primitive
-- statement:
--   The Residue Power Fixed construction uses the exists primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowFixedOfAlgebraic.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowFixedOfAlgebraic.lean#L21-L33

import Mathlib
import Definitions.hex_fc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowFixedOfAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.ResiduePowerFixed

theorem GlobalTheory.ResiduePowerFixed.exists_primitive {Ω : Type} [Field Ω] [Algebra ℚ Ω] (x : Ω) (hx : IsAlgebraic ℚ x) :
    ∃ p : ℤ[X], p.IsPrimitive ∧ aeval x p = 0 := by sorry
