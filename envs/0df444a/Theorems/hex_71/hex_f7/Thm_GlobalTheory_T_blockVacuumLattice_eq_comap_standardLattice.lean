-- Prove2me | Theorems.hex_71.hex_f7.Thm_GlobalTheory_T_blockVacuumLattice_eq_comap_standardLattice
-- name    : GlobalTheory.T.blockVacuumLattice_eq_comap_standardLattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:27:36.669755+00:00
-- url     : https://prove2.me/theorems/71f78558-1d30-5a6b-a7d4-e15d75254ad7
-- title:
--   T: block Vacuum Lattice eq comap standard Lattice
-- statement:
--   The T construction uses the block Vacuum Lattice eq comap standard Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVacuumLatticeEqComapStandardLatticeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVacuumLatticeEqComapStandardLatticeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_82.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeEqComapStandardLattice
import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_e9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeEqComapStandardLatticeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.blockVacuumLattice_eq_comap_standardLattice : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (n n' : ℕ), StandardLatticesGL3.LaB D (TaylorLogMetric.tor0 D cc δ) (bas B n n') = (stdLat B.L (Ix D n n')).comap (phi B n n' : TaylorLogMetric.VC D (n * 2) (n' * 2) →ₗ[ℂ] (Ix D n n' → ℂ)).toAddMonoidHom := by sorry
