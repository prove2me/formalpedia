-- Prove2me | Theorems.hex_68.hex_19.Thm_GlobalTheory_UPoinc_USum_ClassTerms_one_class
-- name    : GlobalTheory.UPoinc.USum.ClassTerms.one_class
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:01:28.063001+00:00
-- url     : https://prove2.me/theorems/68199dcd-61d2-5270-bd80-a05bbdc23bdf
-- title:
--   Class Terms: one class
-- statement:
--   The Class Terms construction uses the one class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeClassSumsOfTermsPrescribedNorms.lean#L52-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeClassSumsOfTermsPrescribedNorms.lean#L52-L191

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_16.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeClassSumsOfTermsPrescribedNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum GlobalTheory.UPoinc.USum.ClassTerms

theorem GlobalTheory.UPoinc.USum.ClassTerms.one_class {p : ℕ} [Fact p.Prime] {Y K : Type} [Nonempty Y] [Nonempty K] (q : Y → ℝ) (s : PadicAlgCl p)
    (n : Y → ℕ) (hq : Tendsto q cofinite atTop) (hs : ∀ χ, ‖s‖ ^ n χ = Real.exp (-q χ))
    (C : Set Y) (χ₀ : Y) (h0 : χ₀ ∈ C) (hmin : ∀ χ ∈ C, q χ₀ ≤ q χ) (G : K → PadicAlgCl p)
    (hG : ∀ κ, ‖G κ‖ ≤ Real.exp (-q χ₀))
    (hG' : (∀ χ ∈ C, χ ≠ χ₀ → q χ₀ < q χ) → ∃ κ, ‖G κ‖ = Real.exp (-q χ₀)) :
    ∃ t : Y → K → PadicAlgCl p, (∀ χ ∈ C, ∀ κ, ‖t χ κ‖ ≤ Real.exp (-q χ)) ∧
      (∀ χ ∈ C, ∃ κ, ‖t χ κ‖ = Real.exp (-q χ)) ∧ ∀ κ, HasSum (fun χ : C => t χ κ) (G κ) := by sorry
