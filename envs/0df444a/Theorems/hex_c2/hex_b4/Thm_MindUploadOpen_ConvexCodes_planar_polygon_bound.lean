-- Prove2me | Theorems.hex_c2.hex_b4.Thm_MindUploadOpen_ConvexCodes_planar_polygon_bound
-- name    : MindUploadOpen.ConvexCodes.planar_polygon_bound
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:30:28.03365+00:00
-- url     : https://prove2.me/theorems/c2b4d679-25a4-5cf6-922a-befe4dc55e81
-- title:
--   Planar open convex neural codes have polygon realizations with controlled vertex count
-- statement:
--   A neural code $C$ on $n$ neurons containing the empty codeword and realizable by planar open convex sets can be realized by interiors of polygons in the same plane, with total chosen vertex count at most $4\cdot6^n\cdot(n+1)!$.
-- source:
--   Bukh and Jeffs, Planar convex codes are decidable, Theorem 1(ii). https://arxiv.org/html/2207.06290v2 。原著の有界集合の規約について、空コード語を含む有限コードの開凸実現は、全コード語の代表点を含む十分大きい開球との共通部分に置き換えて有界にできます。この準備を証明に含めます。

import Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes

open scoped BigOperators

theorem MindUploadOpen.ConvexCodes.planar_polygon_bound
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (hempty : (∅ : Finset (Fin n)) ∈ C)
    (h : MindUploadOpen.ConvexCodes.OpenConvexIn n 2 C) :
    ∃ V : Fin n → Finset (MindUploadOpen.ConvexCodes.Space 2),
      MindUploadOpen.ConvexCodes.codeOf
        (MindUploadOpen.ConvexCodes.polygonalFamily V) = C ∧
      (∑ i : Fin n, (V i).card) ≤ 4 * 6 ^ n * Nat.factorial (n + 1) := by
  sorry
