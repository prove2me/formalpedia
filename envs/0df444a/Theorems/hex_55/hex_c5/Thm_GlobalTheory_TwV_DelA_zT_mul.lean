-- Prove2me | Theorems.hex_55.hex_c5.Thm_GlobalTheory_TwV_DelA_zT_mul
-- name    : GlobalTheory.TwV.DelA.zT_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:55:02.236216+00:00
-- url     : https://prove2.me/theorems/55c5f26a-086c-5931-b285-28a2f466cb2e
-- title:
--   Del A: z T mul
-- statement:
--   The Del A construction uses the z T mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OddTwistedFrameDetFunctionMulUpperTriangular.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OddTwistedFrameDetFunctionMulUpperTriangular.lean#L35-L45

import Mathlib
import Definitions.hex_3a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SgRevNeZero
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OddTwistedFrameDetFunctionMulUpperTriangular
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)

theorem GlobalTheory.TwV.DelA.zT_mul {n : ℕ} (x β : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) :
    zT X D pos (fun τ => x τ * β τ) = fun τ => zT X D pos x τ *
      (if IsOddPos (pos.symm τ).2 then ((β τ)⁻¹).transpose.submatrix Fin.rev Fin.rev else β τ) := by sorry
