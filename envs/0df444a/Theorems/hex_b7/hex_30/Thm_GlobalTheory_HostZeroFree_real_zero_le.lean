-- Prove2me | Theorems.hex_b7.hex_30.Thm_GlobalTheory_HostZeroFree_real_zero_le
-- name    : GlobalTheory.HostZeroFree.real_zero_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:03:58.067928+00:00
-- url     : https://prove2.me/theorems/b73093ad-8f0e-57ee-af5b-3f6e6f4e6f95
-- title:
--   Host Zero Free: real zero le
-- statement:
--   The Host Zero Free construction uses the real zero le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoprimeFourMulTwoPow.lean#L173-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoprimeFourMulTwoPow.lean#L173-L246

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow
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
open GlobalTheory GlobalTheory.HostZeroFree

theorem GlobalTheory.HostZeroFree.real_zero_le {x eps : ℝ} {e q d N : ℕ} [NeZero N] (hq : q ≠ 0) (hd : d ≠ 0)
    (hbox : Boxq x eps q d) {χ : DirichletCharacter ℂ N} (h : GlobalTheoryTheory.IsCharE (2 ^ e) q d χ)
    (hN : N ∣ 4 * 2 ^ e * q * d) (h2 : χ ^ 2 = 1) (h1 : χ ≠ 1) {ρ : ℂ} (h0 : 0 < ρ.re)
    (him : ρ.im = 0) (hz : DirichletCharacter.LFunction χ ρ = 0) : ρ.re ≤ 1 - 1 / 400 := by sorry
