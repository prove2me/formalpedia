-- Prove2me | Theorems.hex_65.hex_2b.Thm_GlobalTheory_KZ_intCast_eq_of_dvd_sub
-- name    : GlobalTheory.KZ.intCast_eq_of_dvd_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:42:35.2578+00:00
-- url     : https://prove2.me/theorems/652b9b6e-049c-50b1-8d39-39f512a0a42d
-- title:
--   KZ: int Cast eq of dvd sub
-- statement:
--   The KZ construction uses the int Cast eq of dvd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsScalarGamma1CapGamma0ModLevel.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsScalarGamma1CapGamma0ModLevel.lean#L7-L8

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_73.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsScalarGamma1CapGamma0ModLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.intCast_eq_of_dvd_sub {k : ℕ} {x y : ℤ} (h : (k : ℤ) ∣ x - y) : (x : ZMod k) = (y : ZMod k) := by sorry
