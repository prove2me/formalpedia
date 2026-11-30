-- Prove2me | Theorems.hex_d9.hex_ca.Thm_GlobalTheory_RatCount_CoefHt_exists_mulHeight_coeff_minpoly_le
-- name    : GlobalTheory.RatCount.CoefHt.exists_mulHeight_coeff_minpoly_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:27:30.686103+00:00
-- url     : https://prove2.me/theorems/d9caa90e-421d-5a4e-89ca-5b1478e67074
-- title:
--   Coef Ht: exists mul Height coeff minpoly le
-- statement:
--   The Coef Ht construction uses the exists mul Height coeff minpoly le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMulHeightMinpolyCoeffLeRelativeHeight.lean#L17-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMulHeightMinpolyCoeffLeRelativeHeight.lean#L17-L84

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceMinpolyCoeffLePowMaxEmbeddingsStatement
import Definitions.hex_9c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NnnormMinpolyCoeffFinitePlaceLePowStatement
import Definitions.hex_d4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMulHeightMinpolyCoeffLeRelativeHeight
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
open GlobalTheory GlobalTheory.RatCount GlobalTheory.RatCount.CoefHt
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Classical

theorem GlobalTheory.RatCount.CoefHt.exists_mulHeight_coeff_minpoly_le : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∃ (c : ℝ) (a : ℕ),
    ∀ (x : E) (j : ℕ), Height.mulHeight₁ ((minpoly F x).coeff j) ≤ c * (GlobalTheory.RatCount.htE F x : ℝ) ^ a := by sorry
