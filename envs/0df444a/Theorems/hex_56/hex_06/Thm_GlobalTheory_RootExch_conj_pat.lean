-- Prove2me | Theorems.hex_56.hex_06.Thm_GlobalTheory_RootExch_conj_pat
-- name    : GlobalTheory.RootExch.conj_pat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:44:00.228439+00:00
-- url     : https://prove2.me/theorems/5606cb8a-99dd-5a55-8371-23f1fceac4a9
-- title:
--   Root Exch: conj pat
-- statement:
--   The Root Exch construction uses the conj pat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L45-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L45-L72

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.RootExch.conj_pat {Φ Φ₁ E : Fin N → Fin N → Prop} (hE : ∀ a, ¬ E a a) {u v p q : Fin N} (hpq : E p q)
    (H : ∀ x y, (x = u ∨ Φ x u) → (v = y ∨ Φ v y) → Φ₁ x y ∧ (E x y → x = p ∧ y = q))
    {A B : Mt g N} (hA : InPat Φ A) (hB : InPat Φ B) (t : ZMod g) :
    InPat Φ₁ (1 + A * Matrix.single u v t * B) ∧
      sumAt E (1 + A * Matrix.single u v t * B) = A p u * t * B v q := by sorry
