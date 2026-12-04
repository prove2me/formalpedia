-- Prove2me | Theorems.hex_6e.hex_e0.Thm_GlobalTheory_LieHt_SemiFib_exists_isLeast_hermLength
-- name    : GlobalTheory.LieHt.SemiFib.exists_isLeast_hermLength
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:02.094024+00:00
-- url     : https://prove2.me/theorems/6ee03df7-0db4-56bb-9e7f-f02bb88456ac
-- title:
--   Semi Fib: exists is Least herm Length
-- statement:
--   The Semi Fib construction uses the exists is Least herm Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLeastHermLength.lean#L46-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLeastHermLength.lean#L46-L103

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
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

theorem GlobalTheory.LieHt.SemiFib.exists_isLeast_hermLength {g : ℕ} (hg : 0 < g) (Λ : Submodule ℤ (Fin g → ℂ)) [hd : DiscreteTopology Λ]
    (hfull : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) {Hm : Matrix (Fin g) (Fin g) ℂ}
    (hp : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re) :
    ∃ t : ℝ, IsLeast {t | ∃ z ∈ Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} t ∧ 0 < t := by sorry
