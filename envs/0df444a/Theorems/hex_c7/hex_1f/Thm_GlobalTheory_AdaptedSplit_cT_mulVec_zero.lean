-- Prove2me | Theorems.hex_c7.hex_1f.Thm_GlobalTheory_AdaptedSplit_cT_mulVec_zero
-- name    : GlobalTheory.AdaptedSplit.cT_mulVec_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:38.816226+00:00
-- url     : https://prove2.me/theorems/c71f2e59-048e-5033-acd6-ce3997492de0
-- title:
--   Adapted Split: c T mul Vec zero
-- statement:
--   The Adapted Split construction uses the c T mul Vec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameFirstColumnNonzeroOrthogonal.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameFirstColumnNonzeroOrthogonal.lean#L14-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_1b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameFirstColumnNonzeroOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.AdaptedSplit

theorem GlobalTheory.AdaptedSplit.cT_mulVec_zero {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n r : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (Y : Matrix (Fin n) (Fin (r + 1)) E) (z : Fin n → E) :
    ((Formalism.UG.cT (σ : E →+* E) Y * J) *ᵥ z) 0 = hE σ J (GlobalTheory.EisMidHt.firstColumn Y) z := by sorry
