-- Prove2me | Theorems.hex_8d.hex_0d.Thm_P2M_GlobalTheory_FlagFormDeg_coeff_pderiv__48931e6a297f
-- name    : P2M_GlobalTheory_FlagFormDeg_coeff_pderiv__48931e6a297f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:28.229136+00:00
-- url     : https://prove2.me/theorems/8d0de1ca-1ff2-544a-8581-2ac001509745
-- title:
--   P2 M Global Theory Flag Form Deg coeff pderiv  48931e6a297f: P2 M Global Theory Flag Form Deg coeff pderiv  48931e6a297f
-- statement:
--   The P2 M Global Theory Flag Form Deg coeff pderiv  48931e6a297f construction uses the P2 M Global Theory Flag Form Deg coeff pderiv  48931e6a297f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L25-L43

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
omit [Fintype V]

theorem P2M_GlobalTheory_FlagFormDeg_coeff_pderiv__48931e6a297f (P : MvPolynomial V ℝ) (x : V) (m : V →₀ ℕ) :
    (pderiv x P).coeff m = ((m x : ℝ) + 1) * P.coeff (m + Finsupp.single x 1) := by sorry

alias «GlobalTheory».«FlagFormDeg».«coeff_pderiv'» := P2M_GlobalTheory_FlagFormDeg_coeff_pderiv__48931e6a297f
