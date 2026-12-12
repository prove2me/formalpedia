-- Prove2me | Theorems.hex_97.hex_f2.Thm_NonAbelianSidonDichotomy_dic6_dic10_gap2_certified
-- name    : NonAbelianSidonDichotomy.dic6_dic10_gap2_certified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:50.052059+00:00
-- url     : https://prove2.me/theorems/97f2a616-c295-5c2b-ad98-a10828d66368
-- title:
--   Dic6 dic10 gap2 certified: Theorem 24: In-Kernel Certification of +2 Double-Coset Q-Sidon Witnesses on Dic_6 and Dic_10
-- statement:
--   Theorem 24: In-Kernel Certification of +2 Double-Coset Q-Sidon Witnesses on Dic_6 and Dic_10
--       (Theorem 4.1(2)): U={0,1,5}, V={0,3} in Dic_6 (size 5) and U={0,1,3,7}, V={0,5} in Dic_10 (size 6).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.dic6_dic10_gap2_certified` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2521-L2530

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.dic6_dic10_gap2_certified :
    IsLSidon (dicOps 6 (by decide)) (fun p => ∃ i : Fin 5, p = dic6Wit i) ∧
    (∀ i j : Fin 5, dic6Wit i = dic6Wit j → i = j) ∧
    IsLSidon (dicOps 10 (by decide)) (fun p => ∃ i : Fin 6, p = dic10Wit i) ∧
    (∀ i j : Fin 6, dic10Wit i = dic10Wit j → i = j) := by sorry
