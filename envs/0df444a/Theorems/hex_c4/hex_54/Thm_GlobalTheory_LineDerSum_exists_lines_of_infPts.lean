-- Prove2me | Theorems.hex_c4.hex_54.Thm_GlobalTheory_LineDerSum_exists_lines_of_infPts
-- name    : GlobalTheory.LineDerSum.exists_lines_of_infPts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:12:30.403478+00:00
-- url     : https://prove2.me/theorems/c454bd95-03a6-5803-843f-2fa4a6fbce19
-- title:
--   Line Der Sum: exists lines of inf Pts
-- statement:
--   The Line Der Sum construction uses the exists lines of inf Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineToGAdDerivative.lean#L70-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineToGAdDerivative.lean#L70-L96

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixOneParameterGroupEqExpOfContinuous
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open scoped TensorProduct Matrix ContDiff
open GlobalTheory GlobalTheory.LineDerSum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.LineDerSum.exists_lines_of_infPts (hcm : IsCMExt F E σ) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (δ : ℝ → GAd σ J)
    (hc : Continuous δ) (h0 : δ 0 = 1) (hm : ∀ s t, δ (s + t) = δ s * δ t) (hi : ∀ t, δ t ∈ infPts σ J) :
    ∃ (r : ℕ) (β : Fin r → ℝ → GAd σ J), (∀ i, IsRealLine σ J (β i)) ∧
      ∀ f, IsSm σ J f → ∀ g, HasDerivAt (fun t : ℝ => f (g * δ t)) (∑ i, lineDer (β i) f g) 0 := by sorry
