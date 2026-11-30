-- Prove2me | Theorems.hex_aa.hex_97.Thm_GlobalTheory_T_constant_term_translate_formula
-- name    : GlobalTheory.T.constant_term_translate_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:35:17.754793+00:00
-- url     : https://prove2.me/theorems/aa97da89-418f-4d5d-babb-87fc25af43c1
-- title:
--   T: constant term translate formula
-- statement:
--   The T construction uses the constant term translate formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermTranslateFormulaStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermTranslateFormulaStatement.lean#L6-L7

import Mathlib
import Definitions.hex_90.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermTranslateFormula
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_72.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermTranslateFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.constant_term_translate_formula : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (φ : Sm E a), (∀ (γ : GL (Fin a) E) (g : GA E a), φ.1 (ratGL E a γ * g) = φ.1 g) → IsOpen {k | finRep E a k φ = φ} → ∀ [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E)) (𝓕 : Set (BlockIx a r → Ad E)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratN E a r) 𝓕 μ → ∀ (y : BlockIx a r → Ad E) (g : GA E a), ∫ x in 𝓕, φ.1 (unip x * (unip y * g)) ∂μ = ∫ x in 𝓕, φ.1 (unip x * g) ∂μ := by sorry
