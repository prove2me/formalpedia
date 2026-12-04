-- Prove2me | Theorems.hex_c7.hex_8e.Thm_GlobalTheory_SchurEquiv_blk_eq
-- name    : GlobalTheory.SchurEquiv.blk_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:37:19.036276+00:00
-- url     : https://prove2.me/theorems/c78e65bb-7423-5a73-bb9d-8ae6a43ff0d8
-- title:
--   Schur Equiv: blk eq
-- statement:
--   The Schur Equiv construction uses the blk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionWhittakerEquivariant.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionWhittakerEquivariant.lean#L35-L36

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionWhittakerEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurEquiv
open Matrix
variable {R : Type} [CommRing R]
variable {m r : ℕ}

theorem GlobalTheory.SchurEquiv.blk_eq (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) :
    blk M = fromBlocks (Aof M) (Bof M) (Cof M) (Dof M) := by sorry
