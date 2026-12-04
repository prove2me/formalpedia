-- Prove2me | Theorems.hex_d5.hex_95.Thm_GlobalTheory_GramParity_coords_eq
-- name    : GlobalTheory.GramParity.coords_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:37:49.585648+00:00
-- url     : https://prove2.me/theorems/d5951e87-1193-56f5-a411-7bdeb9e2c257
-- title:
--   Gram Parity: coords eq
-- statement:
--   The Gram Parity construction uses the coords eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenOrdLConjGramDetOfUnitGramAdicCompletion.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenOrdLConjGramDetOfUnitGramAdicCompletion.lean#L53-L61

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenOrdLConjGramDetOfUnitGramAdicCompletion
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GramParity
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.GramParity.coords_eq {n : ℕ} (V : Submodule L (Fin n → L)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b c : Module.Basis ι L V) :
    (Matrix.of fun i k => (b i : Fin n → L) k) =
      (c.toMatrix b)ᵀ * (Matrix.of fun i k => (c i : Fin n → L) k) := by sorry
