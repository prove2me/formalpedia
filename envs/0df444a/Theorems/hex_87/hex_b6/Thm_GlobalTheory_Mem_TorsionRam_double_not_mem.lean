-- Prove2me | Theorems.hex_87.hex_b6.Thm_GlobalTheory_Mem_TorsionRam_double_not_mem
-- name    : GlobalTheory.Mem.TorsionRam.double_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:41:55.529034+00:00
-- url     : https://prove2.me/theorems/87b6f6e9-0c36-5ea6-bdaf-e00f218569af
-- title:
--   Torsion Ram: double not mem
-- statement:
--   The Torsion Ram construction uses the double not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvdDiscrTorsionField.lean#L37-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvdDiscrTorsionField.lean#L37-L70

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
variable {k : Type} [Field k] (V : ValuationSubring k)
variable [DecidableEq k] {V} (W : WeierstrassCurve V)

theorem GlobalTheory.Mem.TorsionRam.double_not_mem (h20 : (2 : k) ≠ 0) (h2 : (2 : k)⁻¹ ∈ V) {x y : k}
    (h : (W.map V.subtype).toAffine.Nonsingular x y) (hx : x ∉ V) :
    ∃ x' y' h', Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ x' ∉ V ∧
      x' * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) = x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by sorry
