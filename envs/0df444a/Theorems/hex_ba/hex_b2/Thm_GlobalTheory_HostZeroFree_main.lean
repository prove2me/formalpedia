-- Prove2me | Theorems.hex_ba.hex_b2.Thm_GlobalTheory_HostZeroFree_main
-- name    : GlobalTheory.HostZeroFree.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:45:56.630695+00:00
-- url     : https://prove2.me/theorems/bab24471-9463-5a3b-8fcc-4eee4418cf93
-- title:
--   Host Zero Free: main
-- statement:
--   The Host Zero Free construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoprimeFourMulTwoPow.lean#L248-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoprimeFourMulTwoPow.lean#L248-L292

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow
import Theorems.hex_d1.hex_2e.Thm_GlobalTheory_QuadPrim_main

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

theorem GlobalTheory.HostZeroFree.main : Formalism.ZeroFreeDirichlet.ZFRDirichlet → ∃ c : ℝ, 0 < c ∧ ∀ (x eps : ℝ) (e q d : ℕ), Rowq x eps (2 ^ e) q d → Boxq x eps q d → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), GlobalTheoryTheory.IsCharE (2 ^ e) q d χ → N ∣ 4 * 2 ^ e * q * d ∧ ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → c / Real.log (4 * 2 ^ e * q * d * (|ρ.im| + 3)) ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log (4 * 2 ^ e * q * d * (|ρ.im| + 3)) := by sorry
