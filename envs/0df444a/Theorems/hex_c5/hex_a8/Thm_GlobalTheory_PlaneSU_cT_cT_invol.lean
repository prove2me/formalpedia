-- Prove2me | Theorems.hex_c5.hex_a8.Thm_GlobalTheory_PlaneSU_cT_cT_invol
-- name    : GlobalTheory.PlaneSU.cT_cT_invol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:33:28.42527+00:00
-- url     : https://prove2.me/theorems/c5a8d27e-d94f-535a-9145-d7ad320e0d42
-- title:
--   Plane SU: c T c T invol
-- statement:
--   The Plane SU construction uses the c T c T invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingKernelEqOneAddLowRankOfUnitary.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingKernelEqOneAddLowRankOfUnitary.lean#L14-L16

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingKernelEqOneAddLowRankOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.PlaneSU
open Formalism.UG

theorem GlobalTheory.PlaneSU.cT_cT_invol {R : Type} [CommRing R] (c : R →+* R) (hc : ∀ x, c (c x) = x) {m p : Type}
    (P : Matrix m p R) : cT c (cT c P) = P := by sorry
