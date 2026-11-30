-- Prove2me | Theorems.hex_4a.hex_31.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ReadingWithSpecialisation_IsModulus_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation.IsModulus.unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:59.500357+00:00
-- url     : https://prove2.me/theorems/4a314bc6-c5df-515d-b84f-4e7607e95fc5
-- title:
--   Is Modulus: unique
-- statement:
--   The Is Modulus construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ClassSums/ReadingWithSpecialisation.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ClassSums/ReadingWithSpecialisation.lean#L57-L62

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_ClassSums_ReadingWithSpecialisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation.IsModulus.unique {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {w : E}
    {v : TF n g} {ρ ρ' : ℝ} (h : IsModulus X bas idx w v ρ) (h' : IsModulus X bas idx w v ρ')
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) (hu : IsUnitFr X x) {θ : (Fin g → ℂ) → ℂ}
    (h1 : IsTheta1 X bas idx w x X.Λ θ) (h2 : MeanOne X bas idx x X.Λ θ) {z : Fin n → Fin g → ℂ}
    (hz : thA X bas idx v x z ≠ 0) : ρ = ρ' := by sorry
