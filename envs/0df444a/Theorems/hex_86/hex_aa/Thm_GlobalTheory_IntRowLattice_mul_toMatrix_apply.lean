-- Prove2me | Theorems.hex_86.hex_aa.Thm_GlobalTheory_IntRowLattice_mul_toMatrix_apply
-- name    : GlobalTheory.IntRowLattice.mul_toMatrix_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:49.206845+00:00
-- url     : https://prove2.me/theorems/86aad69c-ce1f-43cd-a643-04a06e3cab4c
-- title:
--   Int Row Lattice: mul to Matrix apply
-- statement:
--   The Int Row Lattice construction uses the mul to Matrix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean#L79-L82

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IntRowLattice.mul_toMatrix_apply {n d : ℕ} (bK : Module.Basis (Fin d) k (Fin d → k)) (Y : Matrix (Fin n) (Fin d) k) (i j) :
    (Y * (bK.toMatrix (Pi.basisFun k (Fin d)))ᵀ) i j = bK.repr (Y i) j := by sorry
