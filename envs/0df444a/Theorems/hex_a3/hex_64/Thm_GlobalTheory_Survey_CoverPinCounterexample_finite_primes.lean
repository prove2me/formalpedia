-- Prove2me | Theorems.hex_a3.hex_64.Thm_GlobalTheory_Survey_CoverPinCounterexample_finite_primes
-- name    : GlobalTheory.Survey.CoverPinCounterexample.finite_primes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:49.125795+00:00
-- url     : https://prove2.me/theorems/a3641777-8e09-5785-8a17-4c7daf09d647
-- title:
--   Cover Pin Counterexample: finite primes
-- statement:
--   The Cover Pin Counterexample construction uses the finite primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/ExistsCovPinIff.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/ExistsCovPinIff.lean#L91-L97

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CoverPinCounterexample
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {n : ℕ}
variable {Xo c}

theorem GlobalTheory.Survey.CoverPinCounterexample.finite_primes {Tup : Type} (dδ : Tup → DeltaDat Xo c n) (h : CovPin Xo c dδ) :
    {q : ℕ | q.Prime ∧ ∃ t, ∃ P : Ideal (𝓞 E), P ≠ ⊤ ∧ (dδ t).I ≤ P ∧ (q : 𝓞 E) ∈ P}.Finite := by sorry
