-- Prove2me | Theorems.hex_49.hex_4d.Thm_GlobalTheory_T_image_rationalOrthComplementUnitary_eq_rationalStabilizer
-- name    : GlobalTheory.T.image_rationalOrthComplementUnitary_eq_rationalStabilizer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:34:20.98093+00:00
-- url     : https://prove2.me/theorems/494de187-dc32-500b-ac4f-5815e51340ed
-- title:
--   T: image rational Orth Complement Unitary eq rational Stabilizer
-- statement:
--   The T construction uses the image rational Orth Complement Unitary eq rational Stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ImageRationalOrthComplementUnitaryEqRationalStabStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ImageRationalOrthComplementUnitaryEqRationalStabStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImageRationalOrthComplementUnitaryEqRationalStab
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_bb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImageRationalOrthComplementUnitaryEqRationalStabStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.image_rationalOrthComplementUnitary_eq_rationalStabilizer : ∀ (I : AutInst) (D : Sib I) (s : Bool) (x : Fin I.n → I.E) (A : Matrix (Fin I.n) (Fin D.n) I.E) (xf : I.Gf), IsPerp D s x A xf → ∀ (jv : ∀ v, Formalism.REAL.UJ (D.ε v) →* Formalism.REAL.UJ (I.ε v)) (jf : D.inst.Gf →* I.Gf), IsInfEmb D x A jv → IsFinEmb D x A jf → embA D jv jf '' D.inst.GFset = stabF I x := by sorry
