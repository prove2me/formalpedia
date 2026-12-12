-- Prove2me | Theorems.hex_ce.hex_15.Thm_NonAbelianSidonDichotomy_dic_gen_qsidon_uv_iff
-- name    : NonAbelianSidonDichotomy.dic_gen_qsidon_uv_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:51.150202+00:00
-- url     : https://prove2.me/theorems/ce15808a-ad1b-557b-bf33-e0653ed5d928
-- title:
--   Dic gen qsidon uv iff: Theorem 13: Exact Generalized Dicyclic (U, V) Q-Sidon Criterion (Theorem 4.1(1)),
-- statement:
--   Theorem 13: Exact Generalized Dicyclic (U, V) Q-Sidon Criterion (Theorem 4.1(1)),
--       universally for EVERY abelian group H with involution z (z^2 = 1), specializing to Dic_n!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.dic_gen_qsidon_uv_iff` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1445-L1556

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.dic_gen_qsidon_uv_iff {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (U V : H → Prop) :
    IsLSidon (dicGenOps Hops z hz2) (fun p => if p.2 then V p.1 else U p.1) ↔
      (IsLSidon Hops.toGroupOps U ∧
       IsLSidon Hops.toGroupOps V ∧
       (∀ u1 u2 v1 v2 : H, U u1 → U u2 → V v1 → V v2 → u1 ≠ u2 → v1 ≠ v2 →
          Hops.mul u1 (Hops.inv u2) ≠ Hops.mul v1 (Hops.inv v2)) ∧
       (∀ u1 u2 v1 v2 : H, U u1 → U u2 → V v1 → V v2 →
          Hops.mul u1 v1 = Hops.mul u2 v2 → u1 = u2 ∧ v1 = v2) ∧
       (∀ u1 u2 v1 v2 : H, U u1 → U u2 → V v1 → V v2 →
          Hops.mul u1 v1 ≠ Hops.mul (Hops.mul u2 v2) z)) := by sorry
