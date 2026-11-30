-- Prove2me | Theorems.hex_71.hex_bd.Thm_GlobalTheory_HostZeroFree_level_dvd_of_isCharE
-- name    : GlobalTheory.HostZeroFree.level_dvd_of_isCharE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:04:18.984128+00:00
-- url     : https://prove2.me/theorems/71bd3ab5-8c3d-5723-8a7e-29d9098b4185
-- title:
--   Host Zero Free: level dvd of is Char E
-- statement:
--   The Host Zero Free construction uses the level dvd of is Char E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoprimeFourMulTwoPow.lean#L125-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoprimeFourMulTwoPow.lean#L125-L163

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

theorem GlobalTheory.HostZeroFree.level_dvd_of_isCharE {n q d N : ℕ} [NeZero N] (hn : n ≠ 0) (hq : q.Prime) (hd : d.Prime)
    (hq4 : q % 4 = 3) (hd4 : d % 4 = 3) {χ : DirichletCharacter ℂ N}
    (h : GlobalTheoryTheory.IsCharE n q d χ) : N ∣ 4 * n * q * d := by sorry
