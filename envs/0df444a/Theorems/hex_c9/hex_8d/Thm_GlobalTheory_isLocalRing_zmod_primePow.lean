-- Prove2me | Theorems.hex_c9.hex_8d.Thm_GlobalTheory_isLocalRing_zmod_primePow
-- name    : GlobalTheory.isLocalRing_zmod_primePow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:57:36.747803+00:00
-- url     : https://prove2.me/theorems/c98d9dc0-ccbe-5580-935b-293b307ba7d6
-- title:
--   Global Theory: is Local Ring zmod prime Pow
-- statement:
--   The Global Theory construction uses the is Local Ring zmod prime Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L74-L76

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.isLocalRing_zmod_primePow (l b : ℕ) [Fact l.Prime] (hb : b ≠ 0) : IsLocalRing (ZMod (l ^ b)) := by sorry
