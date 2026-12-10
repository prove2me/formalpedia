-- Prove2me | Theorems.hex_b1.hex_ae.Thm_GlobalTheory_MBLow_Cl_Ev_wQ_core
-- name    : GlobalTheory.MBLow.Cl.Ev.wQ_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T21:13:15.7829+00:00
-- url     : https://prove2.me/theorems/b1ae474f-4730-529c-bd09-3e6660ea44f7
-- title:
--   Ev: w Q core
-- statement:
--   The Ev construction uses the w Q core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvTEqTerm.lean#L141-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvTEqTerm.lean#L141-L187

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_9c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductMulVecEqTransposeMulVec
import Definitions.hex_de.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharBlockPeriodMatrixFourierJacobiExpansion
import Definitions.hex_90.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvTEqTerm
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.Ev
variable {N : NumD ℂ} {g' r g : ℕ} {bX : Module.Basis (Fin r) ℤ N.X} (d : CD N g' r bX)

theorem GlobalTheory.MBLow.Cl.Ev.wQ_core {k t : ℕ} (hk : k = 2 * t + 1) (p : N.QT k) (y : N.X)
    (hy : Multiplicative.toAdd (p : Multiplicative N.X × N.Gt).1 = y) (x : Fin g' → ℂ) (M' n' : Fin g' → ℤ)
    (hb : (p : Multiplicative N.X × N.Gt).2.b = d.ex x)
    (hkx : (k : ℂ) • x = perV d.τ M' n' + d.t12 *ᵥ co bX y) (e4 : ℂ)
    (hs : ((p : Multiplicative N.X × N.Gt).2.s y : ℂ) * d.fr (d.t12 *ᵥ co bX y + x) =
      e4 * d.fr (d.t12 *ᵥ co bX y) * d.fr x) :
    (N.wQ p : ℂ) * d.fr x ^ k *
      ((e4 * Complex.exp (2 * Real.pi * Complex.I * (cv n' ⬝ᵥ (d.t12 *ᵥ co bX y + x)))) ^ t * autV d.τ d.a d.b M' n' 0) =
      Complex.exp (Real.pi * Complex.I * (co bX y ⬝ᵥ d.t22 *ᵥ co bX y) + 2 * Real.pi * Complex.I * (co bX y ⬝ᵥ d.b2)) *
        Complex.exp (2 * Real.pi * Complex.I * (cv n' ⬝ᵥ d.t12 *ᵥ co bX y)) ^ (t + 1) := by sorry
