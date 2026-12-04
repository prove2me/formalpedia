-- Prove2me | Theorems.hex_d6.hex_b7.Thm_GlobalTheory_SchurEquiv_Dof_isUT
-- name    : GlobalTheory.SchurEquiv.Dof_isUT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:21:40.261072+00:00
-- url     : https://prove2.me/theorems/d6b7d0d0-43f3-5d4a-9831-9bce24506fbc
-- title:
--   Schur Equiv: Dof is UT
-- statement:
--   The Schur Equiv construction uses the Dof is UT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionWhittakerEquivariant.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionWhittakerEquivariant.lean#L49-L50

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

theorem GlobalTheory.SchurEquiv.Dof_isUT (hU : IsUT U) : IsUT (Dof U) := by sorry
