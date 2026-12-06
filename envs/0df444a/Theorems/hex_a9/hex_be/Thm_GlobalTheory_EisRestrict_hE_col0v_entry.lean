-- Prove2me | Theorems.hex_a9.hex_be.Thm_GlobalTheory_EisRestrict_hE_col0v_entry
-- name    : GlobalTheory.EisRestrict.hE_col0v_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:52:41.317791+00:00
-- url     : https://prove2.me/theorems/a9be3aa0-ef86-5066-8509-d43e94a41f22
-- title:
--   Eis Restrict: h E col0v entry
-- statement:
--   The Eis Restrict construction uses the h E col0v entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameOrthogonalDimension.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameOrthogonalDimension.lean#L15-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_52.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameOrthogonalDimension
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

theorem GlobalTheory.EisRestrict.hE_col0v_entry {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n r : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (A B : Matrix (Fin n) (Fin (r + 1)) E) :
    hE σ J (GlobalTheory.EisMidHt.firstColumn A) (GlobalTheory.EisMidHt.firstColumn B) = (Formalism.UG.cT (σ : E →+* E) A * J * B) 0 0 := by sorry
