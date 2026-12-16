-- Prove2me | Theorems.hex_ad.hex_5f.Thm_GlobalTheory_MinorCoef_hasDerivAt_evZ
-- name    : GlobalTheory.MinorCoef.hasDerivAt_evZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:10:44.122635+00:00
-- url     : https://prove2.me/theorems/ad5fea7d-aea6-5b73-a655-4e3e16885933
-- title:
--   Minor Coef: has Deriv At ev Z
-- statement:
--   The Minor Coef construction uses the has Deriv At ev Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L117-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L117-L138

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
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

theorem GlobalTheory.MinorCoef.hasDerivAt_evZ (z : ℂ → Matrix (Ix P Q) (Ix R S) ℂ) (z' : Matrix (Ix P Q) (Ix R S) ℂ) (t : ℂ)
    (hz : ∀ i a, HasDerivAt (fun s => z s i a) (z' i a) t) (f : Pol P Q R S) :
    HasDerivAt (fun s => evZ (z s) f) (∑ l : Ln P Q R S, z' l.1 l.2 * evZ (z t) (pderiv l f)) t := by sorry
