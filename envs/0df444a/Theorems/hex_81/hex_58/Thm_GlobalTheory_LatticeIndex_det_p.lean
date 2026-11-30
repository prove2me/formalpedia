-- Prove2me | Theorems.hex_81.hex_58.Thm_GlobalTheory_LatticeIndex_det_p
-- name    : GlobalTheory.LatticeIndex.det_p
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:11:54.115774+00:00
-- url     : https://prove2.me/theorems/81584488-baa4-4f51-a0f7-49bbfb5709ff
-- title:
--   Lattice Index: det p
-- statement:
--   The Lattice Index construction uses the det p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L356-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L356-L386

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
omit hw

theorem GlobalTheory.LatticeIndex.det_p (hN : N ≠ 0) : algebraMap (𝓞 E) E A.p.det * (A.k₁ : E) ^ n =
    (A.k : E) ^ n * A.ga.det * algebraMap (𝓞 E) E A.g.det := by sorry
