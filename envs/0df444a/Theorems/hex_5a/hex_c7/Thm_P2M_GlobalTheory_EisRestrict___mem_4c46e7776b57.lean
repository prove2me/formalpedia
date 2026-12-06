-- Prove2me | Theorems.hex_5a.hex_c7.Thm_P2M_GlobalTheory_EisRestrict___mem_4c46e7776b57
-- name    : P2M_GlobalTheory_EisRestrict___mem_4c46e7776b57
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:48:43.75625+00:00
-- url     : https://prove2.me/theorems/5ac783fd-b447-5593-8151-1977c08e17d9
-- title:
--   P2 M Global Theory Eis Restrict   mem 4c46e7776b57: P2 M Global Theory Eis Restrict   mem 4c46e7776b57
-- statement:
--   The P2 M Global Theory Eis Restrict   mem 4c46e7776b57 construction uses the P2 M Global Theory Eis Restrict   mem 4c46e7776b57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L65-L66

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

theorem P2M_GlobalTheory_EisRestrict___mem_4c46e7776b57 (u : Fin (dim σ J X Y) → E) : ι σ J X Y u ∈ V0 σ J X Y := by sorry

alias «GlobalTheory».«EisRestrict».«ι_mem» := P2M_GlobalTheory_EisRestrict___mem_4c46e7776b57
