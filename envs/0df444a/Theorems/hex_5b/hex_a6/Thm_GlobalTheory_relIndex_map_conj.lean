-- Prove2me | Theorems.hex_5b.hex_a6.Thm_GlobalTheory_relIndex_map_conj
-- name    : GlobalTheory.relIndex_map_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:31.996688+00:00
-- url     : https://prove2.me/theorems/5ba6bc26-e729-540a-b59b-9c469e15ca4e
-- title:
--   Global Theory: rel Index map conj
-- statement:
--   The Global Theory construction uses the rel Index map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjEqOfPowEq.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjEqOfPowEq.lean#L51-L54

import Mathlib
import Definitions.hex_9f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjEqOfPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Subgroup

theorem GlobalTheory.relIndex_map_conj {A : Type} [Group A] (H L : Subgroup A) (g : A) :
    (H.map (MulAut.conj g).toMonoidHom).relIndex (L.map (MulAut.conj g).toMonoidHom) =
      H.relIndex L := by sorry
