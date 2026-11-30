-- Prove2me | Theorems.hex_da.hex_a4.Thm_GlobalTheory_LatticeIndex_detSet_Ln
-- name    : GlobalTheory.LatticeIndex.detSet_Ln
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:59:57.386197+00:00
-- url     : https://prove2.me/theorems/daa4e650-5d16-57bf-bff5-d3d337fd5f37
-- title:
--   Lattice Index: det Set Ln
-- statement:
--   The Lattice Index construction uses the det Set Ln property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L289-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L289-L310

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E] {Λ : GenLat E n} {N ℓ : ℕ} (A : Adapt Λ N ℓ)
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ) (hw : ∀ r : 𝓞 E, w (algebraMap (𝓞 E) E r) ≤ 1)
include hw

theorem GlobalTheory.LatticeIndex.detSet_Ln (h1 : w (A.k₁ : E) = 1) :
    (∀ y ∈ detSet Λ.Ln, w y ≤ w (algebraMap (𝓞 E) E A.g.det)) ∧ algebraMap (𝓞 E) E A.g.det ∈ detSet Λ.Ln := by sorry
