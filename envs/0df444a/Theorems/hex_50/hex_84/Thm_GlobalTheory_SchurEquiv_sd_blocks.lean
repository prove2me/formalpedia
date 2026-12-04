-- Prove2me | Theorems.hex_50.hex_84.Thm_GlobalTheory_SchurEquiv_sd_blocks
-- name    : GlobalTheory.SchurEquiv.sd_blocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:32:34.083766+00:00
-- url     : https://prove2.me/theorems/5084f3da-6170-5d3e-becd-c3434497b753
-- title:
--   Schur Equiv: sd blocks
-- statement:
--   The Schur Equiv construction uses the sd blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionWhittakerEquivariant.lean#L118-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionWhittakerEquivariant.lean#L118-L147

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
variable {U : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R}
variable (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R)

theorem GlobalTheory.SchurEquiv.sd_blocks (U : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) :
    sd U = sd (Aof U) + Bof U (Fin.last m) 0 + sd (Dof U) := by sorry
