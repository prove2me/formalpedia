-- Prove2me | Theorems.hex_49.hex_9a.Thm_GlobalTheory_SliceTwo_slice_mul_finGL
-- name    : GlobalTheory.SliceTwo.slice_mul_finGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:01:24.687541+00:00
-- url     : https://prove2.me/theorems/499a76e0-0a0e-5a5a-84e4-9188976aafc4
-- title:
--   Slice Two: slice mul fin GL
-- statement:
--   The Slice Two construction uses the slice mul fin GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkGLOneCorner.lean#L92-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkGLOneCorner.lean#L92-L111

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwo
open GlobalTheory.LeviGA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.SliceTwo.slice_mul_finGL [MeasurableSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E))
    (𝓕 : Set (BlockIx a r → Ad E)) (hr : r ≤ a) (φ : GA E a → ℂ) (L : Subgroup (GL (Fin a) (Af E)))
    (hφ : ∀ k ∈ L, ∀ g, φ (g * finGL E a k) = φ g) (m₁ : GA E r) (t : GL (Fin a) (Af E)) (κ : Kinf E a)
    (l : GL (Fin (a - r)) (Af E)) (hl : l ∈ levelSub hr t L) (g : GA E (a - r)) :
    slice E μ 𝓕 hr φ m₁ t κ (g * finGL E (a - r) l) = slice E μ 𝓕 hr φ m₁ t κ g := by sorry
