-- Prove2me | Theorems.hex_b4.hex_6f.Thm_KidneyCore_supplementedCore_card
-- name    : KidneyCore.supplementedCore_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:08:59.90435+00:00
-- url     : https://prove2.me/theorems/b46fa6a3-6f6b-5fbf-b98a-cdccecad2c99
-- title:
--   $|V|$ additional donors always suffice
-- statement:
--   In every finite partition exchange economy with vertex set $V$, the $|V|$-supplemented core is nonempty.
--
--   Indeed, adding one compatible altruistic donor for each utility-bearing vertex lets every patient be transplanted, so every organization $i$ receives its maximum possible utility $|U^i|$ and no coalition can strictly improve. This is the trivial bound $d(G)\le|U|\le m$ invoked on the complement of the high-probability event in the proofs of Theorems 4 and 7.
-- source:
--   Gergely Csáji and Thành Nguyen, Core-Stable Kidney Exchange via Altruistic Donors, arXiv:2602.10725v2, proof of Theorem 7, p. 47 ("On the complementary event, the trivial bound d(G) ≤ |U| ≤ m"); proof of Theorem 4, p. 16.

import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation

namespace KidneyCore

theorem supplementedCore_card {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) : HasSupplementedCoreAtMost E (Nat.card V) := by sorry

end KidneyCore
