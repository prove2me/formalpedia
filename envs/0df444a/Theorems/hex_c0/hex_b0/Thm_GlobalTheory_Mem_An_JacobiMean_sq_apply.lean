-- Prove2me | Theorems.hex_c0.hex_b0.Thm_GlobalTheory_Mem_An_JacobiMean_sq_apply
-- name    : GlobalTheory.Mem.An.JacobiMean.sq_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:55:57.830317+00:00
-- url     : https://prove2.me/theorems/c0b06653-7cb9-59f8-a0aa-fe4ee528797b
-- title:
--   Jacobi Mean: sq apply
-- statement:
--   The Jacobi Mean construction uses the sq apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L299-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L299-L303

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)

theorem GlobalTheory.Mem.An.JacobiMean.sq_apply {M : ℕ} (χ : DirichletCharacter ℂ M) (h : χ ^ 2 = 1) {u : ℕ} (hu : Nat.Coprime u M) :
    χ (u : ZMod M) ^ 2 = 1 := by sorry
