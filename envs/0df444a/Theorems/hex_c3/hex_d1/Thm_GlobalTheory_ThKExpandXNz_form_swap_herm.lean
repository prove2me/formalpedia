-- Prove2me | Theorems.hex_c3.hex_d1.Thm_GlobalTheory_ThKExpandXNz_form_swap_herm
-- name    : GlobalTheory.ThKExpandXNz.form_swap_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:47:02.329264+00:00
-- url     : https://prove2.me/theorems/c3d1e109-8d71-554d-a5bc-4048edceacca
-- title:
--   Th KExpand XNz: form swap herm
-- statement:
--   The Th KExpand XNz construction uses the form swap herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedMixedModelVanishing.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedMixedModelVanishing.lean#L43-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEvaluationStatement
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_66.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishingStatement
import Definitions.hex_4f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaEmbeddingExists
import Definitions.hex_83.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaSumsTranslatesVanishStatement
import Definitions.hex_0f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelVanishing
import Theorems.hex_f1.hex_92.Thm_GlobalTheory_IsoXArchDecay_form_swap_herm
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
open GlobalTheory GlobalTheory.ThKExpandXNz
open GlobalTheory.RealFreq Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem GlobalTheory.ThKExpandXNz.form_swap_herm (σ : E →ₐ[F] E) (hσ : ∀ z, σ (σ z) = z) {d : ℕ} (J : Matrix (Fin d) (Fin d) E)
    (hherm : ∀ i j, σ (J j i) = J i j) (x y : Fin d → E) : form σ J y x = σ (form σ J x y) := by sorry
