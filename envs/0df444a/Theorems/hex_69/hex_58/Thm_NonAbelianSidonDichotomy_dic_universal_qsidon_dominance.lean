-- Prove2me | Theorems.hex_69.hex_58.Thm_NonAbelianSidonDichotomy_dic_universal_qsidon_dominance
-- name    : NonAbelianSidonDichotomy.dic_universal_qsidon_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:56.043476+00:00
-- url     : https://prove2.me/theorems/6958ad50-e2a4-5ac2-a778-9b485a27eb5e
-- title:
--   Dic universal qsidon dominance: Theorem 14: Universal Strict Q-Sidon Dominance of Dic(H, z) over Dih(H) (Theorem 4.1(2)):
-- statement:
--   Theorem 14: Universal Strict Q-Sidon Dominance of Dic(H, z) over Dih(H) (Theorem 4.1(2)):
--       For ANY abelian group H with nontrivial involution z (z^2 = 1, z != 1) and ANY Q-Sidon U <= H,
--       lifting (U, {1}) gives a Q-Sidon set in Dic(H, z) of size |U| + 1!
--       In particular, sigma_Q(Dic_n) >= sigma_Q(Z_{2n}) + 1 = sigma_Q(Dih(Z_{2n})) + 1 for ALL n >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.dic_universal_qsidon_dominance` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1558-L1585

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.dic_universal_qsidon_dominance {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (hz1 : z ≠ Hops.one) (U : H → Prop)
    (hU : IsLSidon Hops.toGroupOps U) :
    IsLSidon (dicGenOps Hops z hz2) (fun p => if p.2 then p.1 = Hops.one else U p.1) := by sorry
