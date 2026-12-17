-- Prove2me | Theorems.hex_7a.hex_dd.Thm_GlobalTheory_T_height_decomposition_closed_point
-- name    : GlobalTheory.T.height_decomposition_closed_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:53:56.108477+00:00
-- url     : https://prove2.me/theorems/7add1402-f9c2-5090-a0c2-b953d63225bb
-- title:
--   T: height decomposition closed point
-- statement:
--   The T construction uses the height decomposition closed point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightDecompositionClosedPointStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightDecompositionClosedPointStatement.lean#L9-L10

import Mathlib
import Definitions.hex_87.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDecompositionClosedPoint
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_9d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDecompositionClosedPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_decomposition_closed_point : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (M : Adl C Y) (ι : Type) [Fintype ι] (ρ : ι → Adl C Y) (t : ι → ℝ) (g : ∀ σ, Pts Y σ → ℝ), IsComb M ρ t g → (∀ i (y : AlgPt Y), {v : HeightOneSpectrum (𝓞 F) | ∃ e : TrueGeo.Ext v, (ρ i).lg v e y ≠ 0}.Finite) → ∀ x : Y.X, IsClosed ({x} : Set Y.X) → M.ht x = ∑ i, t i * (ρ i).ht x + (∑ σ : F →+* ℂ, ∑ᶠ (z : Pts Y σ) (_ : under z = x), g σ z) / ((Module.finrank ℚ F : ℝ) * (Nat.card {y : AlgPt Y // below y.1 = x} : ℝ)) := by sorry
