-- Prove2me | Theorems.hex_c5.hex_ba.Thm_GlobalTheory_QuadPrim_changeLevel_nat
-- name    : GlobalTheory.QuadPrim.changeLevel_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:39:59.043544+00:00
-- url     : https://prove2.me/theorems/c5ba171f-e693-5b57-aeb0-fe43df9c7d64
-- title:
--   Quad Prim: change Level nat
-- statement:
--   The Quad Prim construction uses the change Level nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean#L16-L21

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

theorem GlobalTheory.QuadPrim.changeLevel_nat {n m : ℕ} (χ : DirichletCharacter ℂ n) (hm : n ∣ m) {a : ℕ}
    (ha : a.Coprime m) :
    DirichletCharacter.changeLevel hm χ (a : ZMod m) = χ (a : ZMod n) := by sorry
