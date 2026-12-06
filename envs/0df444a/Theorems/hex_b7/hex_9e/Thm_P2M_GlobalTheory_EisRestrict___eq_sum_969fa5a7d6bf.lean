-- Prove2me | Theorems.hex_b7.hex_9e.Thm_P2M_GlobalTheory_EisRestrict___eq_sum_969fa5a7d6bf
-- name    : P2M_GlobalTheory_EisRestrict___eq_sum_969fa5a7d6bf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:46.08949+00:00
-- url     : https://prove2.me/theorems/b79e83db-e112-593d-9a80-0f236f1356a2
-- title:
--   P2 M Global Theory Eis Restrict   eq sum 969fa5a7d6bf: P2 M Global Theory Eis Restrict   eq sum 969fa5a7d6bf
-- statement:
--   The P2 M Global Theory Eis Restrict   eq sum 969fa5a7d6bf construction uses the P2 M Global Theory Eis Restrict   eq sum 969fa5a7d6bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L60-L63

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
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

theorem P2M_GlobalTheory_EisRestrict___eq_sum_969fa5a7d6bf (u : Fin (dim σ J X Y) → E) :
    ι σ J X Y u = ((∑ j, u j • bas σ J X Y j : V0 σ J X Y) : Fin n → E) := by sorry

alias «GlobalTheory».«EisRestrict».«ι_eq_sum» := P2M_GlobalTheory_EisRestrict___eq_sum_969fa5a7d6bf
