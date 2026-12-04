-- Prove2me | Theorems.hex_c5.hex_93.Thm_OnlineListLabeling_fixedShiftBridge
-- name    : OnlineListLabeling.fixedShiftBridge
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T23:47:43.923026+00:00
-- url     : https://prove2.me/theorems/c5932c3f-b5e1-5728-86ea-49bd136cd71d
-- title:
--   Fixed-occupancy Zeno rank shifting by a dummy exchange
-- statement:
--   Let $m$ be the real capacity and $d\le m$ the ceiling on real occupancy. Put $K=m+d$ and assume $0<\eta<1$ and $2m\ge(1+\eta)K$. A uniform shift $q\in\{0,\ldots,m\}$ places $q$ lower dummies before the real items and enough upper dummies afterward to make $K$ ambient items. At a real insertion the new item replaces the first upper dummy. Deletion reverses the exchange.
--
--   There is a history-independent and insertion/deletion-symmetric policy that realizes the corresponding priority-coupled endpoint law on the $m$ real slots. For every legal insertion rank, its mean real edit cost is at most four times the mean of the uniformly ranked ambient deletion cost from $K$ to $K-1$, with the reference count $K$ used on both sides.
-- source:
--   Correction to Bender et al., https://arxiv.org/pdf/2203.02763#page=15 (Theorem 14), using Lemma 6 on PDF page 11.

import Definitions.hex_f7.hex_96.Def_OnlineListLabeling_FixedOccupancyZeno

namespace OnlineListLabeling

theorem fixedShiftBridge (m d : ℕ) (η : ℝ) (hd : d ≤ m) (hη : 0 < η) (hη₁ : η < 1)
    (hcap : (1 + η) * (m + d : ℕ) ≤ (2 * m : ℕ)) :
    ∃ A : HistoryIndependent m d, A.symmetric ∧
      Realizes A (fun n r => fixedShiftZenoLaw m d n η r) ∧
      ∀ (n : ℕ) (h : n + 1 ≤ d) (r : Fin (n + 1)),
        A.insertCost h r ≤ 4 * mean (fixedAmbientEditCost (2 * m) (m + d - 1) η) := by sorry

end OnlineListLabeling
