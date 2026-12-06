-- Prove2me | Theorems.hex_d2.hex_4c.Thm_GlobalTheory_T_eisenstein_line_reps_exist
-- name    : GlobalTheory.T.eisenstein_line_reps_exist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:15:58.608744+00:00
-- url     : https://prove2.me/theorems/d24c2054-74f5-5507-a81f-e76fb3c2bfeb
-- title:
--   T: eisenstein line reps exist
-- statement:
--   The T construction uses the eisenstein line reps exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsExistStatement.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsExistStatement.lean#L15-L23

import Mathlib
import Definitions.hex_da.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExist
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_2d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExistStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eisenstein_line_reps_exist : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
      ∀ T, GlobalTheory.EisCT.IsTransv σ J (col0 X) T →
      ∃ Yr : Set (Fin n → E), GlobalTheory.EisMidHt.IsLineReps σ J (GlobalTheory.EisMidHt.firstColumn X) (GlobalTheory.EisMidHt.firstColumn Y) Yr ∧
        ∃ f : GlobalTheory.EisCT.midSet σ J (col0 X) T → Yr × E, Function.Injective f ∧
          ∀ t, ∃ μ : E, μ ≠ 0 ∧ (matHom _ σ J t.1.1⁻¹).1 *ᵥ GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X) =
            GlobalTheory.EisMidHt.adVec F (μ • ((f t).1.1 + (f t).2 • GlobalTheory.EisMidHt.firstColumn X)) := by sorry
