-- Prove2me | Theorems.hex_6f.hex_b4.Thm_GlobalTheory_LatticeIndex_detSet_La
-- name    : GlobalTheory.LatticeIndex.detSet_La
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:59:58.797993+00:00
-- url     : https://prove2.me/theorems/6fb4f316-ab73-527b-98dd-d31483d8a93a
-- title:
--   Lattice Index: det Set La
-- statement:
--   The Lattice Index construction uses the det Set La property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L312-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L312-L353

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

theorem GlobalTheory.LatticeIndex.detSet_La (h1 : w (A.k : E) = 1) :
    w A.ga.det ≠ 0 ∧ (∀ y ∈ detSet Λ.La, w y ≤ (w A.ga.det)⁻¹) ∧ ∃ y ∈ detSet Λ.La, w y = (w A.ga.det)⁻¹ := by sorry
