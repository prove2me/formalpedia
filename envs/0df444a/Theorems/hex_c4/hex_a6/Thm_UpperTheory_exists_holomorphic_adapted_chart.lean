-- Prove2me | Theorems.hex_c4.hex_a6.Thm_UpperTheory_exists_holomorphic_adapted_chart
-- name    : UpperTheory.exists_holomorphic_adapted_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:10.234699+00:00
-- url     : https://prove2.me/theorems/c4a674c0-a4d2-5d40-8aa1-5b11a56b4c3b
-- title:
--   Upper Theory: exists holomorphic adapted chart
-- statement:
--   The Upper Theory construction uses the exists holomorphic adapted chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsHolomorphicAdaptedChart.lean#L88-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsHolomorphicAdaptedChart.lean#L88-L102

import Mathlib
import Definitions.hex_0f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolAdapted
import Definitions.hex_c5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlag
import Definitions.hex_b0.hex_33.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsHolomorphicAdaptedChart
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open CategoryTheory AlgebraicGeometry GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix
open scoped ComplexOrder
open GlobalTheory.ShFam.Hor GlobalTheory.HermFrame GlobalTheory.Toroidal

theorem UpperTheory.exists_holomorphic_adapted_chart :
    OnCore fun D O x P => ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (y₀ : GlobalTheory.CxPts (O.var c).str σ),
      ∃ (ch : GlobalTheory.AlgChart (O.var c).str σ (O.var c).dim) (U : Set (GlobalTheory.CxPts (O.var c).str σ)) (g : ∀ p : GlobalTheory.CxPts (O.var c).str σ, (O.Φ.C c).FrameAt p),
        y₀ ∈ U ∧ GlobalTheory.BdGram.IsHolAdapted O ch U g := by sorry
