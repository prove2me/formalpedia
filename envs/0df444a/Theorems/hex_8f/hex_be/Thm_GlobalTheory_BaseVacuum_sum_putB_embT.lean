-- Prove2me | Theorems.hex_8f.hex_be.Thm_GlobalTheory_BaseVacuum_sum_putB_embT
-- name    : GlobalTheory.BaseVacuum.sum_putB_embT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:59:37.860961+00:00
-- url     : https://prove2.me/theorems/8fbef67b-bad0-5b7e-8a93-f1dc9d0eb6b5
-- title:
--   Base Vacuum: sum put B emb T
-- statement:
--   The Base Vacuum construction uses the sum put B emb T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVacuumLatticeBasisCoordinateEqCoordinateEqu.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVacuumLatticeBasisCoordinateEqCoordinateEqu.lean#L11-L23

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_ac.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeBasisCoordinateEqCoordinateEqu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
noncomputable section
open GlobalTheory GlobalTheory.BaseVacuum
open scoped BigOperators

theorem GlobalTheory.BaseVacuum.sum_putB_embT (D : D7) {n n' : ℕ} (k : Fin n' × Fin n) (x : Fin 4 → D.host.E) (τ : D.what₂.Tau)
    (z : TaylorLogMetric.VC D (n * 2) (n' * 2)) :
    (∑ a, ∑ c, z τ a c * (starRingEnd ℂ) (TaylorLogMetric.embT D τ (putB D k x a c)))
      = ∑ b : Fin 4, blk D k z (b, τ) * (starRingEnd ℂ) (emb4 D x (b, τ)) := by sorry
