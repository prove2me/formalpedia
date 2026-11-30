-- Prove2me | Theorems.hex_d1.hex_2e.Thm_GlobalTheory_QuadPrim_main
-- name    : GlobalTheory.QuadPrim.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:33:35.72727+00:00
-- url     : https://prove2.me/theorems/d12ec049-13a0-497f-830a-4f6f014f8d2e
-- title:
--   Quad Prim: main
-- statement:
--   The Quad Prim construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean#L138-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean#L138-L187

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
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
open GlobalTheory GlobalTheory.QuadPrim

theorem GlobalTheory.QuadPrim.main : ∀ q d : ℕ, q.Prime → d.Prime → q % 4 = 3 → d % 4 = 3 → q ≠ d → ∀ (i j k : Fin 2), (i.1 + j.1 ≠ 0) → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), GlobalTheoryTheory.Induces χ (fun a => GlobalTheoryTheory.chi8 a ^ k.1 * GlobalTheoryTheory.chDir d a ^ j.1 * GlobalTheoryTheory.psDir q a ^ i.1) (8 * q * d) → N = 8 ^ k.1 * d ^ j.1 * q ^ i.1 ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧ GlobalTheoryTheory.IsRealChar χ ∧ ∀ a : ℕ, 0 < a → (k.1 = 0 → χ (a : ZMod N) = GlobalTheoryTheory.chDir d a ^ j.1 * GlobalTheoryTheory.psDir q a ^ i.1) := by sorry
