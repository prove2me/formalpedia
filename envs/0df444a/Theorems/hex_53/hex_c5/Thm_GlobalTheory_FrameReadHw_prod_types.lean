-- Prove2me | Theorems.hex_53.hex_c5.Thm_GlobalTheory_FrameReadHw_prod_types
-- name    : GlobalTheory.FrameReadHw.prod_types
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:35:59.186121+00:00
-- url     : https://prove2.me/theorems/53c5edd7-566c-5455-91d7-989a8542094b
-- title:
--   Frame Read Hw: prod types
-- statement:
--   The Frame Read Hw construction uses the prod types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L218-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L218-L237

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremal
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
open GlobalTheory GlobalTheory.FrameReadHw
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)}

theorem GlobalTheory.FrameReadHw.prod_types {R : Type} [CommMonoid R] (h : IsEnum H pl) (f : (E →+* ℂ) → R) :
    ∏ σ, f σ = ∏ t, (f (pl t) * f (ComplexEmbedding.conjugate (pl t))) := by sorry
