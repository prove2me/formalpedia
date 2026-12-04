-- Prove2me | Theorems.hex_b2.hex_51.Thm_GlobalTheory_Mem_TorsionRam_mem_of_quartic
-- name    : GlobalTheory.Mem.TorsionRam.mem_of_quartic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:09:27.19383+00:00
-- url     : https://prove2.me/theorems/b2514ac9-84ee-598c-9a04-eb8833a6d492
-- title:
--   Torsion Ram: mem of quartic
-- statement:
--   The Torsion Ram construction uses the mem of quartic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvdDiscrTorsionField.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvdDiscrTorsionField.lean#L22-L33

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

theorem GlobalTheory.Mem.TorsionRam.mem_of_quartic {c a b e f x : k} (hc0 : c ≠ 0) (hc : c⁻¹ ∈ V) (ha : a ∈ V) (hb : b ∈ V) (he : e ∈ V)
    (hf : f ∈ V) (h : c * x ^ 4 + a * x ^ 3 + b * x ^ 2 + e * x + f = 0) : x ∈ V := by sorry
