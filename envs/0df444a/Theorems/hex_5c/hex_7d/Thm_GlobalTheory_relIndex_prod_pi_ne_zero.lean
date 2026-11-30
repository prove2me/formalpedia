-- Prove2me | Theorems.hex_5c.hex_7d.Thm_GlobalTheory_relIndex_prod_pi_ne_zero
-- name    : GlobalTheory.relIndex_prod_pi_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:50.652975+00:00
-- url     : https://prove2.me/theorems/5c7da512-4102-4d04-8121-c33ca3a4ab29
-- title:
--   Global Theory: rel Index prod pi ne zero
-- statement:
--   The Global Theory construction uses the rel Index prod pi ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableMapConjProdPi.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableMapConjProdPi.lean#L25-L40

import Mathlib
import Definitions.hex_4c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.relIndex_prod_pi_ne_zero {A : Type} [Group A] {m : ℕ} {B : Fin m → Type}
    [∀ i, Group (B i)] (H H' : Subgroup A) (K K' : ∀ i, Subgroup (B i))
    (hH : H.relIndex H' ≠ 0) (hK : ∀ i, (K i).relIndex (K' i) ≠ 0) :
    (H.prod (Subgroup.pi Set.univ K)).relIndex (H'.prod (Subgroup.pi Set.univ K')) ≠ 0 := by sorry
