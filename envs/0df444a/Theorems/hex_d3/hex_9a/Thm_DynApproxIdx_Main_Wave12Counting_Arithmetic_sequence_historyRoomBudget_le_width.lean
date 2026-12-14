-- Prove2me | Theorems.hex_d3.hex_9a.Thm_DynApproxIdx_Main_Wave12Counting_Arithmetic_sequence_historyRoomBudget_le_width
-- name    : DynApproxIdx.Main.Wave12Counting.Arithmetic.sequence_historyRoomBudget_le_width
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T02:24:33.8331+00:00
-- url     : https://prove2.me/theorems/d39a88e7-d1bb-5ec9-ad0b-806205ab0b56
-- title:
--   The whole sequence's arena reservation fits the power-one arena
-- statement:
--   **Statement.** For a scale $s \ge 1$, a residual parameter $k \ge 1$ and a restricted sequence $\sigma$, the total arena reservation the split ledger asks for along the whole sequence,
--
--   $$\sum_{\text{remaining edits}} \mathrm{historyRoomBudget}\bigl(\mathrm{windowBound}(k,\sigma),\,|\sigma|\bigr) \;=\; |\sigma| \cdot \mathrm{historyRoomBudget}\bigl(\mathrm{windowBound}(k,\sigma),\,|\sigma|\bigr),$$
--
--   is at most the width $\mathrm{width}(\mathrm{arenaSize}(0,1,s)) = 68 \cdot \mathrm{arenaSize}(0,1,s)$ of the power-one arena at scale $s$.
--
--   **Role.** Together with the per-edit allocation bound this is the arithmetic half of the split ledger: the ledger reserves one budget for each of the remaining edits, and this says the arena can always pay for that reservation. Both sides are linear in $s$ on the restricted regime ($|\sigma| \le 4s$ and the budget is $O(\log^2 s)$ up to the splice constant), which is why the power-one arena suffices; at power zero the same inequality fails for every $s$, since the arena reaches its floor and the log-squared interning term does not.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the space accounting of the fixed-scale image. Definition DynApproxIdx_Main_HistoryRoomBudget (41e15115-b212-50d5-805a-06f65d281859).

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_41.hex_e1.Def_DynApproxIdx_Main_HistoryRoomBudget
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage

namespace DynApproxIdx.Main

open DynBrooks
open FixedScaleController (arenaSize)

namespace Wave12Counting

namespace Arithmetic

theorem sequence_historyRoomBudget_le_width {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    σ.length * Wave12Edit.historyRoomBudget (windowBound k σ) σ.length ≤
      NativeEnterRejectedMode.width (arenaSize 0 1 s) := by
  sorry

end Arithmetic

end Wave12Counting

end DynApproxIdx.Main
