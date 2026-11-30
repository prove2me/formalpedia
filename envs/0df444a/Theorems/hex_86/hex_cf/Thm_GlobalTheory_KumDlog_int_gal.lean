-- Prove2me | Theorems.hex_86.hex_cf.Thm_GlobalTheory_KumDlog_int_gal
-- name    : GlobalTheory.KumDlog.int_gal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:45:07.068015+00:00
-- url     : https://prove2.me/theorems/86cfdf9f-4215-57ff-9836-de6b7ae5e8b6
-- title:
--   Kum Dlog: int gal
-- statement:
--   The Kum Dlog construction uses the int gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L71-L72

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.KumDlog.int_gal (g : Gal p Ω) {x : Ω} (hx : IsInt p x) : IsInt p (g x) := by sorry
