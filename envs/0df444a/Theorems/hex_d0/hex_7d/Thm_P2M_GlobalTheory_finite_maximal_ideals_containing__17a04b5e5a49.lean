-- Prove2me | Theorems.hex_d0.hex_7d.Thm_P2M_GlobalTheory_finite_maximal_ideals_containing__17a04b5e5a49
-- name    : P2M_GlobalTheory_finite_maximal_ideals_containing__17a04b5e5a49
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:09.567148+00:00
-- url     : https://prove2.me/theorems/d07de08d-ce5d-4ddc-9c4c-fb66cc479e49
-- title:
--   P2 M Global Theory finite maximal ideals containing  17a04b5e5a49: P2 M Global Theory finite maximal ideals containing  17a04b5e5a49
-- statement:
--   The P2 M Global Theory finite maximal ideals containing  17a04b5e5a49 construction uses the P2 M Global Theory finite maximal ideals containing  17a04b5e5a49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalDensitiesBoundedAlmostAll.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalDensitiesBoundedAlmostAll.lean#L20-L22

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

theorem P2M_GlobalTheory_finite_maximal_ideals_containing__17a04b5e5a49 : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B),
    f ≠ 0 → {P : Ideal B | P.IsMaximal ∧ f ∈ P}.Finite := by sorry

alias «GlobalTheory».«finite_maximal_ideals_containing'» := P2M_GlobalTheory_finite_maximal_ideals_containing__17a04b5e5a49
