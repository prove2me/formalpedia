-- Prove2me | Theorems.hex_85.hex_3e.Thm_GlobalTheory_TwV_DelA_polDY_colSub
-- name    : GlobalTheory.TwV.DelA.polDY_colSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:43:27.470293+00:00
-- url     : https://prove2.me/theorems/853e68ac-a594-5fd3-9777-3829aab16448
-- title:
--   Del A: pol DY col Sub
-- statement:
--   The Del A construction uses the pol DY col Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorPolynomialCoeffsWeightExtendedByZero.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorPolynomialCoeffsWeightExtendedByZero.lean#L20-L47

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_60.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialCoeffsWeightExtendedByZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MvPolynomial

theorem GlobalTheory.TwV.DelA.polDY_colSub (D : D7) {N N' : ℕ} (hN : N ≤ N') (s : D.what₂.Tau → ℂ) (Q : MvPolynomial (GL3Theta.FrV D N) ℂ)
    (β : D.what₂.Tau → Matrix (Fin N') (Fin N') ℂ) (hβ : ∀ τ r c, c < r → β τ r c = 0) :
    MvPolynomial.map (colSub β : MvPolynomial (GL3Theta.FrV D N') ℂ →+* MvPolynomial (GL3Theta.FrV D N') ℂ) (polDY D s Q (N' := N')) =
      polDY D s (colSub (fun τ => (β τ).submatrix (Fin.castLE hN) (Fin.castLE hN)) Q) (N' := N') := by sorry
