-- Prove2me | Theorems.hex_99.hex_9c.Thm_GlobalTheory_RealLineCont_continuous_of_isRealLine
-- name    : GlobalTheory.RealLineCont.continuous_of_isRealLine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:12.141132+00:00
-- url     : https://prove2.me/theorems/999c7a72-376c-529a-808e-9a1aba8b7506
-- title:
--   Real Line Cont: continuous of is Real Line
-- statement:
--   The Real Line Cont construction uses the continuous of is Real Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineContinuous.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineContinuous.lean#L8-L25

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
open GlobalTheory GlobalTheory.RealLineCont

theorem GlobalTheory.RealLineCont.continuous_of_isRealLine : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (γ : ℝ → GAd σ J), IsRealLine σ J γ → Continuous γ := by sorry
