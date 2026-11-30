-- Prove2me | Theorems.hex_6c.hex_b4.Thm_GlobalTheory_finite_maximal_ideals_containing
-- name    : GlobalTheory.finite_maximal_ideals_containing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:02.786535+00:00
-- url     : https://prove2.me/theorems/6cb49fea-2116-4de0-bccb-c58157c39105
-- title:
--   Global Theory: finite maximal ideals containing
-- statement:
--   The Global Theory construction uses the finite maximal ideals containing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalDensitiesBoundedAlmostAll.lean#L5-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalDensitiesBoundedAlmostAll.lean#L5-L18

import Mathlib
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDensitiesBoundedAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.finite_maximal_ideals_containing (B : Type) [CommRing B] [IsDedekindDomain B] (f : B)
    (hf : f ≠ 0) : {P : Ideal B | P.IsMaximal ∧ f ∈ P}.Finite := by sorry
