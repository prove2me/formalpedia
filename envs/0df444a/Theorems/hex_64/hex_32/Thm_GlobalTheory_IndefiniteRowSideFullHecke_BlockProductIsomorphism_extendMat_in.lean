-- Prove2me | Theorems.hex_64.hex_32.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockProductIsomorphism_extendMat_in
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism.extendMat_in
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:51:15.955138+00:00
-- url     : https://prove2.me/theorems/64321de0-b054-4a45-ac89-98e82ee267ae
-- title:
--   Block Product Isomorphism: extend Mat in
-- statement:
--   The Block Product Isomorphism construction uses the extend Mat in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockProductIsomorphism.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockProductIsomorphism.lean#L37-L40

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
open Formalism.L2.DIV GlobalTheory.FinGL Matrix
variable {F : Type} [Field F] {r d : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism.extendMat_in (e : Fin d ↪ Fin r) (g : Matrix (Fin d) (Fin d) F) (a a' : Fin d) :
    extendMat e g (e a) (e a') = g a a' := by sorry
