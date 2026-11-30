-- Prove2me | Theorems.hex_94.hex_df.Thm_GlobalTheory_ClassFin_ss_of_isSemisimpleRing
-- name    : GlobalTheory.ClassFin.ss_of_isSemisimpleRing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:16:39.269145+00:00
-- url     : https://prove2.me/theorems/94df5734-5246-5091-b7f6-d72c979bb970
-- title:
--   Class Fin: ss of is Semisimple Ring
-- statement:
--   The Class Fin construction uses the ss of is Semisimple Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/InvariantSubspaceNotSemisimple.lean#L78-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/InvariantSubspaceNotSemisimple.lean#L78-L106

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_eb.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantSubspaceNotSemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.ss_of_isSemisimpleRing {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Set (Matrix ι ι ℂ)} (h : IsPre Γ)
    [IsSemisimpleRing (spanAlg h)] : SS Γ := by sorry
