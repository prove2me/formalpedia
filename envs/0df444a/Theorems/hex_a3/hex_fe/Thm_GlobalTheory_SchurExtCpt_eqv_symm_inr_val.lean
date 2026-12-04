-- Prove2me | Theorems.hex_a3.hex_fe.Thm_GlobalTheory_SchurExtCpt_eqv_symm_inr_val
-- name    : GlobalTheory.SchurExtCpt.eqv_symm_inr_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:46.4164+00:00
-- url     : https://prove2.me/theorems/a3fe33d4-f7a4-514f-97fd-ac2510d36e68
-- title:
--   Schur Ext Cpt: eqv symm inr val
-- statement:
--   The Schur Ext Cpt construction uses the eqv symm inr val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L18-L18

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_eb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionCompactSupportModuloUnipotent
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
variable {R : Type} [CommRing R] {m r : ℕ}

theorem GlobalTheory.SchurExtCpt.eqv_symm_inr_val (b : Fin (r + 1)) : (((eqv m r).symm (Sum.inr b)) : ℕ) = m + 1 + b := by sorry
