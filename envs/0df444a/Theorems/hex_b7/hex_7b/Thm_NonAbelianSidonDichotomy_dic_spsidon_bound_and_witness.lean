-- Prove2me | Theorems.hex_b7.hex_7b.Thm_NonAbelianSidonDichotomy_dic_spsidon_bound_and_witness
-- name    : NonAbelianSidonDichotomy.dic_spsidon_bound_and_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:14.214773+00:00
-- url     : https://prove2.me/theorems/b77b1647-d56d-5375-bdb5-7a488f2c4b1c
-- title:
--   Dic spsidon bound and witness: Theorem 17: SP-Sidon bound and witness on Dic(H, z) & Dic_n (Theorem 5.1(3) for Dic_n):
-- statement:
--   Theorem 17: SP-Sidon bound and witness on Dic(H, z) & Dic_n (Theorem 5.1(3) for Dic_n):
--       Any SP-Sidon set in Dic(H, z) has <= 1 element in each coset;
--       and whenever h in H satisfies h^2 != 1 and h^2 != z (e.g. a in Dic_n for n >= 3),
--       {(h, false), (1, true)} is SP-Sidon of size 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.dic_spsidon_bound_and_witness` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1688-L1748

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.dic_spsidon_bound_and_witness {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) :
    (∀ (A : H × Bool → Prop), IsSPSidon (dicGenOps Hops z hz2) A →
      (∀ u1 u2, A (u1, false) → A (u2, false) → u1 = u2) ∧
      (∀ v1 v2, A (v1, true) → A (v2, true) → v1 = v2)) ∧
    (∀ h : H, Hops.mul h h ≠ Hops.one → Hops.mul h h ≠ z →
      IsSPSidon (dicGenOps Hops z hz2) (fun p => p = (h, false) ∨ p = (Hops.one, true))) := by sorry
