-- Prove2me | Theorems.hex_9f.hex_c7.Thm_GlobalTheory_CompanionTheory_Mem_projection_matrix_idempotent_commute
-- name    : GlobalTheory.CompanionTheory.Mem.projection_matrix_idempotent_commute
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:30.896972+00:00
-- url     : https://prove2.me/theorems/9fc7565c-e2f7-56b3-a6ac-8de11cd4b180
-- title:
--   Mem: projection matrix idempotent commute
-- statement:
--   The Mem construction uses the projection matrix idempotent commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndefiniteSideRowLatticeAdopted.lean#L271-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndefiniteSideRowLatticeAdopted.lean#L271-L294

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_88.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdopted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Mem Formalism.DivisionValues Formalism.L2.DIV
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mem

theorem GlobalTheory.CompanionTheory.Mem.projection_matrix_idempotent_commute {K : Type} [Field K] {n d d0 : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (E : Matrix (Fin n) (Fin d) K) (Pr : Matrix (Fin d) (Fin n) K)
    (E0 : Matrix (Fin n) (Fin d0) K) (Pr0 : Matrix (Fin d0) (Fin n) K)
    (h1 : Pr * E = 1) (h0 : Pr0 * E0 = 1) (hAA : A * A = A)
    (hc : E * Pr * A = A * (E * Pr)) (hp : E0 * Pr0 = A * (E * Pr)) :
    E * (Pr * E0) = E0 ∧ (Pr0 * E) * (Pr * E0) = 1 ∧
      LinearMap.range (Pr * E0).mulVecLin = LinearMap.range (Pr * A * E).mulVecLin ∧
      (Pr * A * E) * (Pr * E0) = Pr * E0 := by sorry
