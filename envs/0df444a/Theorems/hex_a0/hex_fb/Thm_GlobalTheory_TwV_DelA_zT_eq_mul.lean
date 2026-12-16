-- Prove2me | Theorems.hex_a0.hex_fb.Thm_GlobalTheory_TwV_DelA_zT_eq_mul
-- name    : GlobalTheory.TwV.DelA.zT_eq_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:46:46.688597+00:00
-- url     : https://prove2.me/theorems/a0fb3d3a-16da-554a-8cd4-13c0b3f4089c
-- title:
--   Del A: z T eq mul
-- statement:
--   The Del A construction uses the z T eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OddTwistedFrameDetFunctionMulDetPowPolynomial.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OddTwistedFrameDetFunctionMulDetPowPolynomial.lean#L54-L61

import Mathlib
import Definitions.hex_3a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SgRevNeZero
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Definitions.hex_da.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OddTwistedFrameDetFunctionMulDetPowPolynomial
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
open Formalism.L2.KerInert.SharpPolyP
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)

theorem GlobalTheory.TwV.DelA.zT_eq_mul {n : ℕ} (x : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) :
    zT X D pos x = fun τ => zA X D pos x τ * dg X D pos x τ := by sorry
