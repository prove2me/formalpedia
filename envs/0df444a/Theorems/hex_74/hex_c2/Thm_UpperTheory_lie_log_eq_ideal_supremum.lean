-- Prove2me | Theorems.hex_74.hex_c2.Thm_UpperTheory_lie_log_eq_ideal_supremum
-- name    : UpperTheory.lie_log_eq_ideal_supremum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:53:11.17676+00:00
-- url     : https://prove2.me/theorems/74c2dc35-538a-534b-ba69-48d845b4bc40
-- title:
--   Upper Theory: lie log eq ideal supremum
-- statement:
--   The Upper Theory construction uses the lie log eq ideal supremum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieLogEqIdealSupremum.lean#L78-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieLogEqIdealSupremum.lean#L78-L122

import Mathlib
import Definitions.hex_6a.hex_d1.Def_Development_AutomorphicArithmetic_DivisorFrames_DualNumberTangentCoordinates
import Definitions.hex_9d.hex_e8.Def_Development_AutomorphicArithmetic_DivisorFrames_PadicCoordinateInfimum
import Definitions.hex_be.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLatticeGenerator
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_37.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPoint
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_2a.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLogEqIdealSupremum
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead

theorem UpperTheory.lie_log_eq_ideal_supremum :
    ∀ (D : D7) (O : Setup D) (y : Pt O.s) (K : Type) [Field K] [NumberField K] (F : SemiFib K) (ι : K →+* Qb), FibTie O y F ι → ∀ (p : ℕ) [Fact p.Prime] (io : Qb →+* ℂ_[p]) (τ : D.host.E →+* ℂ) (i : ℕ), i < O.S.Dw.mult τ → y.lnLie io p false τ i = -Real.log (sSup ((fun b => ‖io (ι b)‖) '' (stepIdeal O F τ i : Set K))) := by sorry
