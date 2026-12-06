-- Prove2me | Theorems.hex_b1.hex_20.Thm_GlobalTheory_EisRestrictDual_conjTranspose_restriction_gram
-- name    : GlobalTheory.EisRestrictDual.conjTranspose_restriction_gram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:01:27.492083+00:00
-- url     : https://prove2.me/theorems/b1204dc6-62dd-57a9-af25-30530ecb031c
-- title:
--   Eis Restrict Dual: conj Transpose restriction gram
-- statement:
--   The Eis Restrict Dual construction uses the conj Transpose restriction gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean#L183-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean#L183-L192

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictDual
open GlobalTheory.EisMidHt (firstColumn)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)
variable {σ J X Y}
variable (hxx : hE σ J (firstColumn X) (firstColumn X) = 0) (hyy : hE σ J (firstColumn Y) (firstColumn Y) = 0)
  (hxy : hE σ J (firstColumn X) (firstColumn Y) = 1) (hyx : hE σ J (firstColumn Y) (firstColumn X) = 1)
include hxx hyy hxy hyx

theorem GlobalTheory.EisRestrictDual.conjTranspose_restriction_gram : Formalism.UG.cT (σ : E →+* E) (1 : Matrix (Fin n) (Fin n) E) * J * P σ J X Y =
    Formalism.UG.cT (σ : E →+* E) (T σ J X Y) * J0 σ J X Y * (1 : Matrix (Fin (dim σ J X Y)) (Fin (dim σ J X Y)) E) := by sorry
