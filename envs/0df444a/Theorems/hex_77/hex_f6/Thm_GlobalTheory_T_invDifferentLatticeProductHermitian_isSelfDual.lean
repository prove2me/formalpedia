-- Prove2me | Theorems.hex_77.hex_f6.Thm_GlobalTheory_T_invDifferentLatticeProductHermitian_isSelfDual
-- name    : GlobalTheory.T.invDifferentLatticeProductHermitian_isSelfDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:55:42.456966+00:00
-- url     : https://prove2.me/theorems/77f6ded8-48f9-560d-990d-abf6696072da
-- title:
--   T: inv Different Lattice Product Hermitian is Self Dual
-- statement:
--   The T construction uses the inv Different Lattice Product Hermitian is Self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDualStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDualStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDifferentLatticeProductHermitianIsSelfDual
import Mathlib
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDifferentLatticeProductHermitianIsSelfDualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.invDifferentLatticeProductHermitian_isSelfDual : ∀ (D : Formalism.BasicNotions.D7) (cc : Ideal (𝓞 D.host.K)) (r : D.host.E) (a : ℕ), cc ≠ ⊥ → GlobalTheory.NormExact.IsScale D cc r → Formalism.MainNotions.StandardLatticesGL3.SD D (GlobalTheory.VacRead.lsB D cc r a) := by sorry
