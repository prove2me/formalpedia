-- Prove2me | Theorems.hex_b9.hex_f0.Thm_GlobalTheory_RealFreqSnd_injective_realTr_form
-- name    : GlobalTheory.RealFreqSnd.injective_realTr_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:25.048298+00:00
-- url     : https://prove2.me/theorems/b9f0589c-ffba-5f21-ac3e-6229e0ffe770
-- title:
--   Real Freq Snd: injective real Tr form
-- statement:
--   The Real Freq Snd construction uses the injective real Tr form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewSpaceRealEmbedding.lean#L42-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewSpaceRealEmbedding.lean#L42-L78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaEmbeddingExists
import Definitions.hex_b3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewSpaceRealEmbedding
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.RealFreqSnd.injective_realTr_form (σ : E →ₐ[F] E) (hσ : ∀ z, σ (σ z) = z) (h2 : Module.finrank F E = 2) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (hdet : J.det ≠ 0) {ι : Type} (b : Module.Basis ι ℚ (Fin n → E)) :
    Function.Injective fun (ξ : Fin n → E) (j : ι) => realTr F (form σ J ξ (b j)) := by sorry
