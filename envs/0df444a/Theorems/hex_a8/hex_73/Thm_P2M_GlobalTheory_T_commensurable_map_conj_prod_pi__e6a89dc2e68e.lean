-- Prove2me | Theorems.hex_a8.hex_73.Thm_P2M_GlobalTheory_T_commensurable_map_conj_prod_pi__e6a89dc2e68e
-- name    : P2M_GlobalTheory_T_commensurable_map_conj_prod_pi__e6a89dc2e68e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:39.910452+00:00
-- url     : https://prove2.me/theorems/a8733341-089d-4ff2-baad-7414d10f2360
-- title:
--   P2 M Global Theory T commensurable map conj prod pi  e6a89dc2e68e: P2 M Global Theory T commensurable map conj prod pi  e6a89dc2e68e
-- statement:
--   The P2 M Global Theory T commensurable map conj prod pi  e6a89dc2e68e construction uses the P2 M Global Theory T commensurable map conj prod pi  e6a89dc2e68e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableMapConjProdPiStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableMapConjProdPiStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPi
import Mathlib
import Definitions.hex_7d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_commensurable_map_conj_prod_pi__e6a89dc2e68e : ∀ {A : Type} [Group A] {m : ℕ} {B : Fin m → Type} [∀ i, Group (B i)] (H : Subgroup A) (K : ∀ i, Subgroup (B i)) (g : A × ((i : Fin m) → B i)), Subgroup.Commensurable (H.map (MulAut.conj g.1).toMonoidHom) H → (∀ i, Subgroup.Commensurable ((K i).map (MulAut.conj (g.2 i)).toMonoidHom) (K i)) → Subgroup.Commensurable ((H.prod (Subgroup.pi Set.univ K)).map (MulAut.conj g).toMonoidHom) (H.prod (Subgroup.pi Set.univ K)) := by sorry

alias «GlobalTheory».«T».«commensurable_map_conj_prod_pi'» := P2M_GlobalTheory_T_commensurable_map_conj_prod_pi__e6a89dc2e68e
