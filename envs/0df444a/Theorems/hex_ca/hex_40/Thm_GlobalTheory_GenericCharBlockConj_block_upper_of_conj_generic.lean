-- Prove2me | Theorems.hex_ca.hex_40.Thm_GlobalTheory_GenericCharBlockConj_block_upper_of_conj_generic
-- name    : GlobalTheory.GenericCharBlockConj.block_upper_of_conj_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:56:50.546873+00:00
-- url     : https://prove2.me/theorems/ca401092-60a9-47d3-ae56-1f4b7581660f
-- title:
--   Generic Char Block Conj: block upper of conj generic
-- statement:
--   The Generic Char Block Conj construction uses the block upper of conj generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockUpperOfConjGeneric.lean#L11-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockUpperOfConjGeneric.lean#L11-L250

import Mathlib
import Definitions.hex_b4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfGenericCharacter
import Definitions.hex_b1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfConjGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.GenericCharBlockConj
open Matrix GlobalTheory.GenericCharBlock
variable {K : Type} [Field K]

theorem GlobalTheory.GenericCharBlockConj.block_upper_of_conj_generic {A : Type} [CommGroup A] (r t : ℕ) (hr : 2 ≤ r)
    (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1) (b : GL (Fin (r + t)) K) (H : Subgroup (GL (Fin (r + t)) K))
    (χ : H →* A)
    (hU : ∀ g : GL (Fin (r + t)) K, (∀ i j : Fin (r + t), (r ≤ i.val → j.val < r → g.val i j = 0) ∧
      (i.val < r → j.val < i.val → g.val i j = 0) ∧ (i.val < r → i = j → g.val i j = 1)) →
        g ∈ H ∧ b * g * b⁻¹ ∈ H)
    (hgen : ∀ i j : Fin (r + t), i.val + 1 = j.val → j.val < r →
      ∃ (x : K) (h : H), h.val.val = b.val * Matrix.transvection i j x * b⁻¹.val ∧ χ h ≠ 1) :
    ∀ i j : Fin (r + t), r ≤ i.val → j.val < r → b.val i j = 0 := by sorry
