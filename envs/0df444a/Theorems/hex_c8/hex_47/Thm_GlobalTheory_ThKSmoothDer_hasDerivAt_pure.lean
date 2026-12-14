-- Prove2me | Theorems.hex_c8.hex_47.Thm_GlobalTheory_ThKSmoothDer_hasDerivAt_pure
-- name    : GlobalTheory.ThKSmoothDer.hasDerivAt_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:09:12.574359+00:00
-- url     : https://prove2.me/theorems/c847e567-9164-594b-9278-e5bf1c24bfb2
-- title:
--   Th KSmooth Der: has Deriv At pure
-- statement:
--   The Th KSmooth Der construction uses the has Deriv At pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealMultLiftDividedPowers.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealMultLiftDividedPowers.lean#L36-L43

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralSmoothAlongRealLines
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_00.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitianStatement
import Definitions.hex_13.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLaplacianPolDataStatement
import Definitions.hex_47.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultLiftDividedPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
open GlobalTheory GlobalTheory.ThKSmoothDer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKSmoothDer.hasDerivAt_pure {κ : Type} [Fintype κ] (T : ℝ → Module.End ℂ ((κ → AF F) → ℂ)) {f f₁ : SInf F κ}
    (h : ActsD (evI F) (fun t => T t) f f₁) (φ : (v : Pl F) → (κ → Fv F v) → ℂ)
    (hSB : ∀ v, φ v ∈ GlobalTheory.WeilM.SB (κ → Fv F v))
    (hvac : ∀ᶠ v : Pl F in Filter.cofinite,
      φ v = {x | ∀ (i : κ), x i ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v}.indicator 1)
    (y : κ → AF F) : HasDerivAt (fun t => T t (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) y) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₁ φ y) 0 := by sorry
