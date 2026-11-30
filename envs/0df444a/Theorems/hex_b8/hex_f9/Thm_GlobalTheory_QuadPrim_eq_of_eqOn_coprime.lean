-- Prove2me | Theorems.hex_b8.hex_f9.Thm_GlobalTheory_QuadPrim_eq_of_eqOn_coprime
-- name    : GlobalTheory.QuadPrim.eq_of_eqOn_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:11:20.02943+00:00
-- url     : https://prove2.me/theorems/b8f9452b-883b-5f8b-a748-ecbd0818abf4
-- title:
--   Quad Prim: eq of eq On coprime
-- statement:
--   The Quad Prim construction uses the eq of eq On coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean#L51-L72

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

theorem GlobalTheory.QuadPrim.eq_of_eqOn_coprime {N L M : ℕ} [NeZero N] [NeZero L] (hM : M ≠ 0)
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ L)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (h : ∀ a : ℕ, a.Coprime M → χ (a : ZMod N) = ψ (a : ZMod L)) :
    N = L ∧ ∀ a : ℕ, χ (a : ZMod N) = ψ (a : ZMod L) := by sorry
