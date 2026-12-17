-- Prove2me | Theorems.hex_84.hex_c3.Thm_GlobalTheory_AbsDifferent_abs_eq_pow
-- name    : GlobalTheory.AbsDifferent.abs_eq_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:34:35.321154+00:00
-- url     : https://prove2.me/theorems/84c303ed-5af2-531f-8cd1-86ecf0048395
-- title:
--   Abs Different: abs eq pow
-- statement:
--   The Abs Different construction uses the abs eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L97-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L97-L109

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.AbsDifferent
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {w : AbsoluteValue K ℝ}
variable (hw : IsNonarchimedean w) (φ : E →+* K)

theorem GlobalTheory.AbsDifferent.abs_eq_pow (P : HeightOneSpectrum (𝓞 E)) (hP : P.asIdeal = smallIdeal hw φ) {π : 𝓞 E}
    (hπ : P.intValuation π = WithZero.exp (-1)) {x : 𝓞 E} (hx : x ≠ 0) {n : ℕ}
    (hn : P.intValuation x = WithZero.exp (-(n : ℤ))) :
    w (φ (algebraMap (𝓞 E) E x)) = w (φ (algebraMap (𝓞 E) E π)) ^ n := by sorry
