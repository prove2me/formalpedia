-- Prove2me | Theorems.hex_c4.hex_f8.Thm_HousingImprove_preprocess_spec
-- name    : HousingImprove.preprocess_spec
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-14T17:06:38.827125+00:00
-- url     : https://prove2.me/theorems/c4f8089d-b523-5b4d-8e51-749d2621def0
-- title:
--   Specification and linear-time bound of `preprocess`
-- statement:
--   For any housing market $H$ on $\mathrm{Fin}\, n$ represented by Hasse diagrams $I$ (`Represents I H`) and any initial operation count $c \in \mathbb{N}$, running `preprocess I` from counter $c$ returns the same flat Hasse representation $F$ as from $0$ and uses at most $20 \cdot |I| + 1$ unit operations. Moreover, $F$ has $M = \sum_a |A(a)|$ flat nodes partitioned into contiguous blocks $[\mathrm{off}[a], \mathrm{off}[a+1])$ corresponding to `I.verts a`, duplicate-free out-neighbour lists `upF` encoding `I.up`, duplicate-free transposed in-neighbour lists `dnF`, and total arc counts $\sum_v |\mathrm{upF}[v]| = \sum_v |\mathrm{dnF}[v]| = |I| - M$.
-- source:
--   Schlotter, Biró, Fleiner, The core of housing markets from an agent's perspective: Is it worth sprucing up your home?, arXiv:2110.06875v3, Appendix A, p.30 (flat Hasse diagram preprocessing)

import Mathlib
import Definitions.hex_4d.hex_f2.Def_HousingImprove_ttcProg

namespace HousingImprove

theorem preprocess_spec :
    ∀ (n : ℕ) (H : Market (Fin n)) (I : HassePres n) (c : ℕ),
      Represents I H →
      let res := (preprocess I).run c
      let F := res.1
      F = ((preprocess I).run 0).1 ∧
      res.2 ≤ c + 20 * I.size + 1 ∧
      F.off.size = n + 1 ∧
      F.gid.size = F.M ∧
      F.own.size = F.M ∧
      F.upF.size = F.M ∧
      F.dnF.size = F.M ∧
      F.off.getD 0 0 = 0 ∧
      F.off.getD n 0 = F.M ∧
      (∀ a : Fin n, F.off.getD (a.val + 1) 0 = F.off.getD a.val 0 + (I.verts a).length) ∧
      (∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
        let v := F.off.getD a.val 0 + i
        v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = ((I.verts a)[i]).val) ∧
      (∀ v < F.M, (F.upF.getD v #[]).toList.Nodup) ∧
      (∀ v < F.M, (F.dnF.getD v #[]).toList.Nodup) ∧
      (∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length) (w : ℕ),
        w ∈ (F.upF.getD (F.off.getD a.val 0 + i) #[]).toList ↔
          ∃ (j : ℕ) (hj : j < (I.verts a).length),
            w = F.off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]) ∧
      (∀ v < F.M, ∀ w,
        v ∈ (F.dnF.getD w #[]).toList ↔ w < F.M ∧ w ∈ (F.upF.getD v #[]).toList) ∧
      (∀ w < F.M, ∀ v ∈ (F.dnF.getD w #[]).toList, v < F.M) ∧
      F.M + ∑ v : Fin F.M, (F.upF.getD v.val #[]).size = I.size ∧
      ∑ v : Fin F.M, (F.dnF.getD v.val #[]).size = ∑ v : Fin F.M, (F.upF.getD v.val #[]).size := by
  sorry

end HousingImprove
