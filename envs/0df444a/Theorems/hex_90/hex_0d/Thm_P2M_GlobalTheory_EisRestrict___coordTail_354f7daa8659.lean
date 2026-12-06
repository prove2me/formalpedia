-- Prove2me | Theorems.hex_90.hex_0d.Thm_P2M_GlobalTheory_EisRestrict___coordTail_354f7daa8659
-- name    : P2M_GlobalTheory_EisRestrict___coordTail_354f7daa8659
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:35.528975+00:00
-- url     : https://prove2.me/theorems/900d975d-9bdc-52a5-8f73-4beeec4a3e63
-- title:
--   P2 M Global Theory Eis Restrict   coord Tail 354f7daa8659: P2 M Global Theory Eis Restrict   coord Tail 354f7daa8659
-- statement:
--   The P2 M Global Theory Eis Restrict   coord Tail 354f7daa8659 construction uses the P2 M Global Theory Eis Restrict   coord Tail 354f7daa8659 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L80-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.EisRestrict
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)

theorem P2M_GlobalTheory_EisRestrict___coordTail_354f7daa8659 (Z : Matrix (Fin n) (Fin (r + 1)) E) (j : Fin r) (hZ : (fun k => Z k j.succ) ∈ V0 σ J X Y) :
    ι σ J X Y (fun i => coordTail σ J X Y Z i j) = fun k => Z k j.succ := by sorry

alias «GlobalTheory».«EisRestrict».«ι_coordTail» := P2M_GlobalTheory_EisRestrict___coordTail_354f7daa8659
