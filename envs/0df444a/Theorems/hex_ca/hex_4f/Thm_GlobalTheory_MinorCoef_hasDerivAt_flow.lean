-- Prove2me | Theorems.hex_ca.hex_4f.Thm_GlobalTheory_MinorCoef_hasDerivAt_flow
-- name    : GlobalTheory.MinorCoef.hasDerivAt_flow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:11:02.398333+00:00
-- url     : https://prove2.me/theorems/ca4f7d56-bb05-5272-94e5-dac3db20e106
-- title:
--   Minor Coef: has Deriv At flow
-- statement:
--   The Minor Coef construction uses the has Deriv At flow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L174-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L174-L185

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
import Theorems.hex_58.hex_2c.Thm_GlobalTheory_ExpAct_flow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MinorCoef
variable {P Q R S : ℕ}

theorem GlobalTheory.MinorCoef.hasDerivAt_flow {Z : Matrix (Ix P Q) (Ix R S) ℂ} (hZ : OnPos Z) {Y : Mat R S} (hY : IsKC Y) (c t : ℂ)
    (f : Pol P Q R S) : HasDerivAt (fun s => flow Z Y c s f)
      (flow Z Y c t ((fockAct2 P Q R S Y + (c * Y.trace) • (1 : Module.End ℂ (Pol P Q R S))) f)) t := by sorry
