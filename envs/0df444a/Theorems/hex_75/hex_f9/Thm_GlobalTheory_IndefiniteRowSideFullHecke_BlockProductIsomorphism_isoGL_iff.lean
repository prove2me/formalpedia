-- Prove2me | Theorems.hex_75.hex_f9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockProductIsomorphism_isoGL_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism.isoGL_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:45:31.485673+00:00
-- url     : https://prove2.me/theorems/75f9a676-1e04-5da3-a253-be30ac0aad3e
-- title:
--   Block Product Isomorphism: iso GL iff
-- statement:
--   The Block Product Isomorphism construction uses the iso GL iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockProductIsomorphism.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockProductIsomorphism.lean#L88-L91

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism.isoGL_iff {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (ρ : Representation ℂ (GL (Fin d) F) W) (ρ' : Representation ℂ (GL (Fin d) F) W') :
    IsoGL ρ ρ' ↔ Nonempty (Representation.Equiv ρ ρ') := by sorry
