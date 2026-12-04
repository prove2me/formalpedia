-- Prove2me | Theorems.hex_6c.hex_16.Thm_GlobalTheory_BaseVacuum_blk_embV_putB
-- name    : GlobalTheory.BaseVacuum.blk_embV_putB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:56:12.901743+00:00
-- url     : https://prove2.me/theorems/6c16d53f-a109-5d39-aa44-031bcff9bc33
-- title:
--   Base Vacuum: blk emb V put B
-- statement:
--   The Base Vacuum construction uses the blk emb V put B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVacuumLatticeEqComapStandardLattice.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVacuumLatticeEqComapStandardLattice.lean#L18-L26

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_82.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeEqComapStandardLattice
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
open GlobalTheory GlobalTheory.BaseVacuum

theorem GlobalTheory.BaseVacuum.blk_embV_putB (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {n n' : ℕ} (k k' : Fin n' × Fin n)
    (x : Fin 4 → D.host.E) :
    blk D k' (TaylorLogMetric.embV D (TaylorLogMetric.tor0 D cc δ) (putB D k x) : TaylorLogMetric.VC D (n * 2) (n' * 2)) =
      if k' = k then (fun w => TaylorLogMetric.embT D w.2 (x w.1)) else (0 : Fin 4 × D.what₂.Tau → ℂ) := by sorry
