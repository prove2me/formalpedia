-- Prove2me | Theorems.hex_64.hex_50.Thm_GlobalTheory_SchurEquiv_psiN_mkGL
-- name    : GlobalTheory.SchurEquiv.psiN_mkGL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:31:19.764541+00:00
-- url     : https://prove2.me/theorems/6450fbe5-511b-5d2e-a1b7-2841d113c0b2
-- title:
--   Schur Equiv: psi N mk GL
-- statement:
--   The Schur Equiv construction uses the psi N mk GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionWhittakerEquivariant.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionWhittakerEquivariant.lean#L177-L179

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
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem GlobalTheory.SchurEquiv.psiN_mkGL {V : Matrix (Fin k) (Fin k) (Ad E)} (hV : IsUT V) : GlobalTheory.JSW.psiN (mkGL V) = psi (sd V) := by sorry
