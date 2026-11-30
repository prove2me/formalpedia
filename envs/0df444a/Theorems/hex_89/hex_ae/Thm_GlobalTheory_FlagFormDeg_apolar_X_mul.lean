-- Prove2me | Theorems.hex_89.hex_ae.Thm_GlobalTheory_FlagFormDeg_apolar_X_mul
-- name    : GlobalTheory.FlagFormDeg.apolar_X_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:26.936821+00:00
-- url     : https://prove2.me/theorems/89ae3bbb-3c12-5ad3-977e-bef53033ba40
-- title:
--   Flag Form Deg: apolar X mul
-- statement:
--   The Flag Form Deg construction uses the apolar X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L45-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L45-L63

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

theorem GlobalTheory.FlagFormDeg.apolar_X_mul (P Q : MvPolynomial V ℝ) (x : V) :
    apolar P (X x * Q) = apolar (pderiv x P) Q := by sorry
