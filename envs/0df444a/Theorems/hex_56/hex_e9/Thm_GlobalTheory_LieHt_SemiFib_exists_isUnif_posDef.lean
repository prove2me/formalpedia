-- Prove2me | Theorems.hex_56.hex_e9.Thm_GlobalTheory_LieHt_SemiFib_exists_isUnif_posDef
-- name    : GlobalTheory.LieHt.SemiFib.exists_isUnif_posDef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:24:28.938809+00:00
-- url     : https://prove2.me/theorems/56e97899-cb25-5a7c-87be-e85e2b4b2d4d
-- title:
--   Semi Fib: exists is Unif pos Def
-- statement:
--   The Semi Fib construction uses the exists is Unif pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLeastHermLength.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLeastHermLength.lean#L22-L39

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib
variable {K : Type} [Field K] [NumberField K] (F : SemiFib K)

theorem GlobalTheory.LieHt.SemiFib.exists_isUnif_posDef (s : K →+* ℂ) :
    ∃ (Λ : Submodule ℤ (Fin F.P₀.g → ℂ)) (Hm : Matrix (Fin F.P₀.g) (Fin F.P₀.g) ℂ) (W : Fin F.P₀.g → Fin F.P₀.g → ℂ),
      F.IsUnif s Λ Hm W ∧ (Matrix.of fun i j => (Real.pi : ℂ) * hermForm Hm (W j) (W i)).PosDef := by sorry
