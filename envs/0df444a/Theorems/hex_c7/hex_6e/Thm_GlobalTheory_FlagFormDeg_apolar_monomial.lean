-- Prove2me | Theorems.hex_c7.hex_6e.Thm_GlobalTheory_FlagFormDeg_apolar_monomial
-- name    : GlobalTheory.FlagFormDeg.apolar_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:26.505976+00:00
-- url     : https://prove2.me/theorems/c76e90e7-b60e-57d8-8257-8dd4cad5608a
-- title:
--   Flag Form Deg: apolar monomial
-- statement:
--   The Flag Form Deg construction uses the apolar monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L18-L22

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
omit [DecidableEq V]

theorem GlobalTheory.FlagFormDeg.apolar_monomial (P : MvPolynomial V ℝ) (m : V →₀ ℕ) (c : ℝ) :
    apolar P (monomial m c) = c * ((∏ x, ((m x).factorial : ℝ)) * P.coeff m) := by sorry
