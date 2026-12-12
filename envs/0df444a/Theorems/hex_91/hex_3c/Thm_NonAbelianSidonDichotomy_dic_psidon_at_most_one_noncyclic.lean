-- Prove2me | Theorems.hex_91.hex_3c.Thm_NonAbelianSidonDichotomy_dic_psidon_at_most_one_noncyclic
-- name    : NonAbelianSidonDichotomy.dic_psidon_at_most_one_noncyclic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:59.662135+00:00
-- url     : https://prove2.me/theorems/913cd3b7-f2e4-5f4d-b832-c5e8d88975c3
-- title:
--   Dic psidon at most one noncyclic: Theorem 15: Dicyclic P-Sidon non-cyclic coset cap |A cap xH| <= 1 (Theorem 4.1(3))
-- statement:
--   Theorem 15: Dicyclic P-Sidon non-cyclic coset cap |A cap xH| <= 1 (Theorem 4.1(3)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.dic_psidon_at_most_one_noncyclic` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1587-L1595

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.dic_psidon_at_most_one_noncyclic {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (A : H × Bool → Prop)
    (hP : IsPSidon (dicGenOps Hops z hz2) A) (v1 v2 : H)
    (ha : A (v1, true)) (hb : A (v2, true)) : v1 = v2 := by sorry
