-- Prove2me | Theorems.hex_cb.hex_4a.Thm_GlobalTheory_TwV_DelA_trDY_smul
-- name    : GlobalTheory.TwV.DelA.trDY_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:50:30.343873+00:00
-- url     : https://prove2.me/theorems/cb4a6dec-7e55-5238-8f86-a2bda779d094
-- title:
--   Del A: tr DY smul
-- statement:
--   The Del A construction uses the tr DY smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorPolynomialOfRealisingValue.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorPolynomialOfRealisingValue.lean#L10-L20

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_20.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPolynomialOddDegreeOfRealisesFramePolyStatement
import Definitions.hex_1b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetTwistedFrameOperatorIdentityDenominatorStatement
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialOfRealisingValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem GlobalTheory.TwV.DelA.trDY_smul {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ) (D : D7)
    {N N' : ℕ} {ι : ℂ →+* Kc} (e : GL3Theta.Idx D N N' → X.ZA j)
    (Φ₀ : MvPolynomial (GL3Theta.FrV D N') ℂ →ₛₗ[ι] XspC (X.Pj (j + 1)) Kc)
    (R : MvPolynomial (GL3Theta.Idx D N N') (MvPolynomial (GL3Theta.FrV D N') ℂ)) (r : ℂ) :
    trDY X Kc j D e Φ₀ (r • R) = ι r • trDY X Kc j D e Φ₀ R := by sorry
