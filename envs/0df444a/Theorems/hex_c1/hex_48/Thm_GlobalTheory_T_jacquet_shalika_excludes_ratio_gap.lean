-- Prove2me | Theorems.hex_c1.hex_48.Thm_GlobalTheory_T_jacquet_shalika_excludes_ratio_gap
-- name    : GlobalTheory.T.jacquet_shalika_excludes_ratio_gap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:39:04.367982+00:00
-- url     : https://prove2.me/theorems/c148f976-dfb1-5906-b90a-d511ac1e382b
-- title:
--   T: jacquet shalika excludes ratio gap
-- statement:
--   The T construction uses the jacquet shalika excludes ratio gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetShalikaExcludesRatioGapStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetShalikaExcludesRatioGapStatement.lean#L6-L10

import Mathlib
import Definitions.hex_d2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetShalikaExcludesRatioGap
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetShalikaExcludesRatioGapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_shalika_excludes_ratio_gap : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (τ : GlobalTheory.CuspRep.CuspSub E 2)
    (w : HeightOneSpectrum (𝓞 E)) (ρ : GlobalTheory.CuspRep.SmIrr (GL (Fin 2) (w.adicCompletion E)))
    (χ₁ χ₂ : (w.adicCompletion E)ˣ →* ℂˣ), GlobalTheory.Published.JacquetShalikaBound → (GlobalTheory.CuspRep.CG.mk τ).IsUnitary →
    τ.IsLocComp w ρ → IsUnramAt w χ₁ → IsUnramAt w χ₂ → IsDetProdConstAt w 1 1 χ₁ χ₂ ρ.ρ → RatioGapAt w χ₁ χ₂ → False := by sorry
