-- Prove2me | Theorems.hex_bf.hex_70.Thm_GlobalTheory_LevGChar_i_redMat_mul
-- name    : GlobalTheory.LevGChar.i_redMat_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:28:57.727123+00:00
-- url     : https://prove2.me/theorems/bf701abc-7a00-5ffc-9e90-60744be51dd7
-- title:
--   Lev GChar: i red Mat mul
-- statement:
--   The Lev GChar construction uses the i red Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean#L381-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean#L381-L410

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.LevGChar.i_redMat_mul {R : Type} [CommRing R] {r : ℕ} (h : r ≤ n) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)))
    (red : ↥(v.adicCompletionIntegers (maximalRealSubfield L)) →+* R) (hred : ∀ z : ↥(v.adicCompletionIntegers (maximalRealSubfield L)), Valued.v (z : v.adicCompletion (maximalRealSubfield L)) < 1 → red z = 0) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    NX.InParah v r x → NX.InParah v r y →
      NX.redMat v red (NX.topR h (x * y)) = NX.redMat v red (NX.topR h x) * NX.redMat v red (NX.topR h y) := by sorry
