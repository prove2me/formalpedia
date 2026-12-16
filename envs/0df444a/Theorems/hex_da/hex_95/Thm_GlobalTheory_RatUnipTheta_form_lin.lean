-- Prove2me | Theorems.hex_da.hex_95.Thm_GlobalTheory_RatUnipTheta_form_lin
-- name    : GlobalTheory.RatUnipTheta.form_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:45:49.587581+00:00
-- url     : https://prove2.me/theorems/da95ed42-6944-559a-aeee-ccc68b0d2fab
-- title:
--   Rat Unip Theta: form lin
-- statement:
--   The Rat Unip Theta construction uses the form lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentEleventh.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentEleventh.lean#L37-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_44.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentEleventh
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
noncomputable section
open GlobalTheory GlobalTheory.RatUnipTheta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.RatUnipTheta.form_lin {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b : E) (x y z : Fin n → E) {d₂ : ℕ}
    (ι : Matrix (Fin n) (Fin d₂) E) (u : Fin d₂ → E) :
    form σ J (a • x + b • y + ι *ᵥ u) z = a * form σ J x z + b * form σ J y z + form σ J (ι *ᵥ u) z := by sorry
