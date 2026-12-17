-- Prove2me | Theorems.hex_bc.hex_b7.Thm_GlobalTheory_TwV_DelA_phiC_eq_of_realises
-- name    : GlobalTheory.TwV.DelA.phiC_eq_of_realises
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:07.835656+00:00
-- url     : https://prove2.me/theorems/bcb7e1d4-710b-50b0-bf0b-2c1eb063c2cb
-- title:
--   Del A: phi C eq of realises
-- statement:
--   The Del A construction uses the phi C eq of realises property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearChoiceEqRealisingPolynomial.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearChoiceEqRealisingPolynomial.lean#L9-L18

import Mathlib
import Definitions.hex_f1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalModelPolynomialOnStdFramesInjectiveStatement
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Definitions.hex_c3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearChoiceEqRealisingPolynomial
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

theorem GlobalTheory.TwV.DelA.phiC_eq_of_realises : ∀ {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (i : ℕ) {n : ℕ} (h : (X.Pj i).m + 1 = n) (a : D.what₂.Tau → ℤ) (Q : MvPolynomial (GL3Theta.FrV D n) ℂ) (R : XR (X.Pj i) ℂ), Realises X D pos i h a Q R → phiC X D pos i h a Q = R := by sorry
