-- Prove2me | Theorems.hex_7e.hex_aa.Thm_GlobalTheory_FlagFormDeg_coeff_aeval_lin
-- name    : GlobalTheory.FlagFormDeg.coeff_aeval_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:26.168782+00:00
-- url     : https://prove2.me/theorems/7eaa5bf9-a603-5c19-9ccc-df0a0e818eeb
-- title:
--   Flag Form Deg: coeff aeval lin
-- statement:
--   The Flag Form Deg construction uses the coeff aeval lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L94-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L94-L119

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem GlobalTheory.FlagFormDeg.coeff_aeval_lin (r : V → MvPolynomial E ℝ) (c : E → V → ℝ) (h : ∀ e x, pderiv e (r x) = C (c e x))
    (h0 : ∀ x, constantCoeff (r x) = 0) (S : Finset E) (P : MvPolynomial V ℝ) :
    (aeval r P).coeff (∑ e ∈ S, Finsupp.single e 1) = apolar P (∏ e ∈ S, ∑ x, C (c e x) * X x) := by sorry
