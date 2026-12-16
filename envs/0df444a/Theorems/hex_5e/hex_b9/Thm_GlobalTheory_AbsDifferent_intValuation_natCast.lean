-- Prove2me | Theorems.hex_5e.hex_b9.Thm_GlobalTheory_AbsDifferent_intValuation_natCast
-- name    : GlobalTheory.AbsDifferent.intValuation_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:31:51.744105+00:00
-- url     : https://prove2.me/theorems/5eb919e5-3853-56c2-a4cb-e40930c5a1f9
-- title:
--   Abs Different: int Valuation nat Cast
-- statement:
--   The Abs Different construction uses the int Valuation nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L111-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentValuationBound.lean#L111-L130

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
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

theorem GlobalTheory.AbsDifferent.intValuation_natCast {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 E)) (hpw : (p : 𝓞 E) ∈ P.asIdeal) :
    P.intValuation (p : 𝓞 E) = WithZero.exp (-((Formalism.BasicNotions.eWL E P : ℕ) : ℤ)) := by sorry
