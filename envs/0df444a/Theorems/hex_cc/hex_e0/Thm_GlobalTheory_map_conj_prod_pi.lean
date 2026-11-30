-- Prove2me | Theorems.hex_cc.hex_e0.Thm_GlobalTheory_map_conj_prod_pi
-- name    : GlobalTheory.map_conj_prod_pi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:24.634792+00:00
-- url     : https://prove2.me/theorems/cce04b85-2dfd-51e8-a586-9657a4065941
-- title:
--   Global Theory: map conj prod pi
-- statement:
--   The Global Theory construction uses the map conj prod pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableMapConjProdPi.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableMapConjProdPi.lean#L42-L50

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

theorem GlobalTheory.map_conj_prod_pi {A : Type} [Group A] {m : ℕ} {B : Fin m → Type} [∀ i, Group (B i)]
    (H : Subgroup A) (K : ∀ i, Subgroup (B i)) (g : A × ((i : Fin m) → B i)) :
    (H.prod (Subgroup.pi Set.univ K)).map (MulAut.conj g).toMonoidHom =
      (H.map (MulAut.conj g.1).toMonoidHom).prod
        (Subgroup.pi Set.univ fun i => (K i).map (MulAut.conj (g.2 i)).toMonoidHom) := by sorry
