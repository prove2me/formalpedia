-- Prove2me | Theorems.hex_c4.hex_d3.Thm_GlobalTheory_CoefHeight_nnnorm_coeff_minpoly_le
-- name    : GlobalTheory.CoefHeight.nnnorm_coeff_minpoly_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:14.541192+00:00
-- url     : https://prove2.me/theorems/c4d3526d-fb71-5344-a2fa-c14eb0d8cf7f
-- title:
--   Coef Height: nnnorm coeff minpoly le
-- statement:
--   The Coef Height construction uses the nnnorm coeff minpoly le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NnnormMinpolyCoeffFinitePlaceLePow.lean#L30-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NnnormMinpolyCoeffFinitePlaceLePow.lean#L30-L61

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_0e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NnnormMinpolyCoeffFinitePlaceLePow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open Classical
open GlobalTheory GlobalTheory.CoefHeight
open Polynomial

theorem GlobalTheory.CoefHeight.nnnorm_coeff_minpoly_le (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (x : E) (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    ‖algebraMap F (v.adicCompletion F) ((minpoly F x).coeff j)‖₊ ≤
      max 1 (absFin F v ((1 : v.adicCompletion F) ⊗ₜ[F] x)) ^ Module.finrank F E := by sorry
