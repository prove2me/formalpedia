-- Prove2me | Theorems.hex_97.hex_7d.Thm_UpperTheory_hodge_gram_eq_pi_mul_hermForm_of_exponential
-- name    : UpperTheory.hodge_gram_eq_pi_mul_hermForm_of_exponential
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:37:35.541963+00:00
-- url     : https://prove2.me/theorems/977d18c4-e200-59d9-8679-b8689134f2ac
-- title:
--   Upper Theory: hodge gram eq pi mul herm Form of exponential
-- statement:
--   The Upper Theory construction uses the hodge gram eq pi mul herm Form of exponential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HodgeGramEqPiMulHermFormOfExponential.lean#L122-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HodgeGramEqPiMulHermFormOfExponential.lean#L122-L132

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_37.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPoint
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_7c.hex_5d.Def_Development_AutomorphicArithmetic_DivisorFrames_HodgeGramEqPiMulHermFormOfExponential
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead MonObj
attribute [local instance] Over.cartesianMonoidalCategory

theorem UpperTheory.hodge_gram_eq_pi_mul_hermForm_of_exponential :
    ∀ (D : D7) (O : Setup D) (x : ToroidalCompactificationData O.s) (σ : O.κ.c.F →+* ℂ), Formalism.L2.PjFree.GoodEmb O.κ.c σ → ∀ (yc : GlobalTheory.CxPts (genStr O.s.T.Z) σ), yc.1 (IsLocalRing.closedPoint ℂ) ∉ genBd O.s.T.Z → ∀ (g : ℕ) (exx : (Fin g → ℂ) → (Over.mk (yc.1 ≫ genι O.s.T.Z) ⟶ O.s.T.Z.t.G)) (Hm : Matrix (Fin g) (Fin g) ℂ), GlobalTheory.ShFam.Hor.LogCh.IsExpAt O.s.T.Z.t (yc.1 ≫ genι O.s.T.Z) exx → IsHolTo Set.univ (fun w => (exx w).left) → ((∀ v w : Fin g → ℂ, exx v = 1 → exx w = 1 → ∃ m : ℤ, (hermForm Hm v w).im = m) ∧ (∀ (k : ℕ) (v w : Fin g → ℂ) (ζ : ℂˣ), 0 < k → exx v = 1 → exx w = 1 → (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * ((hermForm Hm v w).im : ℂ) / k) → GlobalTheory.UU.CubWeil O.s.T.Z.t.cub k (exx ((k : ℂ)⁻¹ • v)) (exx ((k : ℂ)⁻¹ • w)) (unitOn ζ))) → ∀ (f : EigFrame O.s.T.Z σ (yc.1 ≫ genι O.s.T.Z)) (Wd : ∀ τ : D.host.E →+* ℂ, Fin (O.S.Dw.mult τ) → Fin g → ℂ), (∀ τ b, IsDerivAt0 (fun w => (exx w).left) (Wd τ b) (f.v τ b)) → ∀ τ a b, (x.hodge σ).gram yc f τ a b = (Real.pi : ℂ) * hermForm Hm (Wd τ b) (Wd τ a) := by sorry
