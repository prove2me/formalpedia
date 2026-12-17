-- Prove2me | Theorems.hex_82.hex_91.Thm_UpperTheory_unfolding_chart_linear_independence
-- name    : UpperTheory.unfolding_chart_linear_independence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:28:20.149732+00:00
-- url     : https://prove2.me/theorems/8291ff96-cb75-5218-bce4-2d2db6c2c59d
-- title:
--   Upper Theory: unfolding chart linear independence
-- statement:
--   The Upper Theory construction uses the unfolding chart linear independence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnfoldingChartLinearIndependence.lean#L12-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnfoldingChartLinearIndependence.lean#L12-L85

import Mathlib
import Definitions.hex_2d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfContinuousReading
import Definitions.hex_19.hex_d2.Def_Development_AutomorphicArithmetic_DivisorFrames_HolomorphicFamilyNonvanishing
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_71.hex_22.Def_Development_AutomorphicArithmetic_DivisorFrames_UnfoldingChartLinearIndependence
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open Topology Filter GlobalTheory GlobalTheory.SecDivision GlobalTheory.Reg GlobalTheory.GenericFrames GlobalTheory.FlatLine GlobalTheory.FlagTan

theorem UpperTheory.unfolding_chart_linear_independence :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (σ : c.F →+* ℂ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → ∀ (h : GenFrEx Xo c) (C : GlobalTheory.Reg.FChart h) (m : ℕ) (ε : Fin m → ℂ), (∀ a : Fin m → c.F, ∑ j, σ (a j) * ε j = 0 → a = 0) → ∀ (e e' : Formalism.L2.Pj.Ix Dw → ℤ) (f : Rul Xo c) (g : Fin m → Rul Xo c), f ∈ secZ Xo c e → (∀ j, g j ∈ secZ Xo c e') → ∀ q : FDSec U.X, (∀ k, ContinuousOn (q k) (U.X k).dom) → (∀ z ∈ framesOn U C.Z, ∑ j, ε j * rdU U (g j) z.1 z.2 = q z.1 z.2 * rdU U f z.1 z.2) → ∀ (a : C.R) (b : Fin m → C.R), a ≠ 0 → (∀ (ψ : C.R →ₐ[c.F] CAt σ) (z : FrPt Xo c (CAt σ)), FrMap ψ C.y z → evR Xo c f z = ψ a) → (∀ (j : Fin m) (ψ : C.R →ₐ[c.F] CAt σ) (z : FrPt Xo c (CAt σ)), FrMap ψ C.y z → evR Xo c (g j) z = ψ (b j)) → ∀ j, a ∣ b j := by sorry
