-- Prove2me | Theorems.hex_88.hex_99.Thm_GlobalTheory_QuadPrim_isPrimitive_mul
-- name    : GlobalTheory.QuadPrim.isPrimitive_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:31:14.507401+00:00
-- url     : https://prove2.me/theorems/8899e1c0-3ab2-55f4-91de-e7731dae158b
-- title:
--   Quad Prim: is Primitive mul
-- statement:
--   The Quad Prim construction uses the is Primitive mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean#L27-L49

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

theorem GlobalTheory.QuadPrim.isPrimitive_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (α : DirichletCharacter ℂ m) (β : DirichletCharacter ℂ n)
    (hα : α.IsPrimitive) (hβ : β.IsPrimitive) :
    DirichletCharacter.IsPrimitive
      (DirichletCharacter.changeLevel (dvd_mul_right m n) α *
        DirichletCharacter.changeLevel (dvd_mul_left n m) β) := by sorry
