-- Prove2me | Theorems.hex_49.hex_64.Thm_GlobalTheory_EisRestrict_cT_mul_mul_apply
-- name    : GlobalTheory.EisRestrict.cT_mul_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:15.094851+00:00
-- url     : https://prove2.me/theorems/496455dc-8ec5-5e54-ab56-4a3e3045b2b3
-- title:
--   Eis Restrict: c T mul mul apply
-- statement:
--   The Eis Restrict construction uses the c T mul mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedWittFrame.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedWittFrame.lean#L22-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_01.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedWittFrame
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
open GlobalTheory GlobalTheory.EisRestrict
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.EisRestrict.cT_mul_mul_apply {a b : ℕ} (A : Matrix (Fin n) (Fin a) E) (K : Matrix (Fin n) (Fin n) E)
    (B : Matrix (Fin n) (Fin b) E) (i : Fin a) (j : Fin b) :
    (Formalism.UG.cT (σ : E →+* E) A * K * B) i j = hE σ K (fun k => A k i) (fun k => B k j) := by sorry
