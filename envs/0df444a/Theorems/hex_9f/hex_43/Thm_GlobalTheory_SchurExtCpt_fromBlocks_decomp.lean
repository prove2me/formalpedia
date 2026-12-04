-- Prove2me | Theorems.hex_9f.hex_43.Thm_GlobalTheory_SchurExtCpt_fromBlocks_decomp
-- name    : GlobalTheory.SchurExtCpt.fromBlocks_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:31.043514+00:00
-- url     : https://prove2.me/theorems/9f431446-813b-57e4-b77e-4371d1c266d8
-- title:
--   Schur Ext Cpt: from Blocks decomp
-- statement:
--   The Schur Ext Cpt construction uses the from Blocks decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionCompactSupportModuloUnipotent.lean#L27-L38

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
variable {R : Type} [CommRing R] {m r : ℕ}

theorem GlobalTheory.SchurExtCpt.fromBlocks_decomp {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) (uA cA : Matrix (Fin a) (Fin a) R)
    (uD cD : Matrix (Fin b) (Fin b) R) (hD : IsUnit D.det) (hA : uA * cA = A - B * D⁻¹ * C) (hD' : uD * cD = D) :
    fromBlocks uA (B * D⁻¹ * uD) 0 uD * fromBlocks cA 0 (cD * (D⁻¹ * C)) cD = fromBlocks A B C D := by sorry
