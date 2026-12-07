-- Prove2me | Theorems.hex_9c.hex_64.Thm_GlobalTheory_RealFreqSnd_symp_freq_snd
-- name    : GlobalTheory.RealFreqSnd.symp_freq_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:54:19.004047+00:00
-- url     : https://prove2.me/theorems/9c64f85b-bb9e-5306-bd90-7c9e4606b133
-- title:
--   Real Freq Snd: symp freq snd
-- statement:
--   The Real Freq Snd construction uses the symp freq snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewSpaceRealEmbedding.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewSpaceRealEmbedding.lean#L18-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaEmbeddingExists
import Definitions.hex_b3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewSpaceRealEmbedding
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.RealFreqSnd
open Matrix GlobalTheory.RealFreq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RealFreqSnd.symp_freq_snd (σ : E →ₐ[F] E) {n d : ℕ} (JX : Matrix (Fin n) (Fin n) E) (JW : Matrix (Fin d) (Fin d) E)
    (y x : Fin n → E) (hyx : form σ JX y x = 1) (w : Fin d → E) {N : ℕ} (q : Fin N → Fin d → E) (t : Fin N → ℝ) :
    symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F JW) (vecMulVec (incV F y) (incV F w))
      (vecMulVec (incV F x) (∑ j, realAd F (t j) • incV F (q j))) =
      ∑ j, realAd F (t j) * Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) (-form σ JW w (q j))) := by sorry
