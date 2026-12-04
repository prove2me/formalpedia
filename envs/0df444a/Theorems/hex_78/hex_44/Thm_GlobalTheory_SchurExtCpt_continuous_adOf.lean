-- Prove2me | Theorems.hex_78.hex_44.Thm_GlobalTheory_SchurExtCpt_continuous_adOf
-- name    : GlobalTheory.SchurExtCpt.continuous_adOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:35.523386+00:00
-- url     : https://prove2.me/theorems/78443bb6-e4c8-5d3d-8e50-81e6d11b12d8
-- title:
--   Schur Ext Cpt: continuous ad Of
-- statement:
--   The Schur Ext Cpt construction uses the continuous ad Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L115-L118

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_eb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionCompactSupportModuloUnipotent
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
open GlobalTheory GlobalTheory.SchurExtCpt
open Matrix
variable {E : Type} [Field E] [NumberField E] {m r : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.SchurExtCpt.continuous_adOf : Continuous (adOf (E := E) (m := m) (r := r)) := by sorry
