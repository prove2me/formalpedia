-- Prove2me | Theorems.hex_66.hex_ba.Thm_GlobalTheory_SchurExtCpt_eqv_symm_inl_val
-- name    : GlobalTheory.SchurExtCpt.eqv_symm_inl_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:29.133015+00:00
-- url     : https://prove2.me/theorems/66ba5579-8b83-5d03-ba21-53a6a44ae00d
-- title:
--   Schur Ext Cpt: eqv symm inl val
-- statement:
--   The Schur Ext Cpt construction uses the eqv symm inl val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L16-L16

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

theorem GlobalTheory.SchurExtCpt.eqv_symm_inl_val (a : Fin (m + 1)) : (((eqv m r).symm (Sum.inl a)) : ℕ) = a := by sorry
