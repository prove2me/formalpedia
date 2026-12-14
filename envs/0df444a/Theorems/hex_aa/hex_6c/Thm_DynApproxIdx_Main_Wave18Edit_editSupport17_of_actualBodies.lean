-- Prove2me | Theorems.hex_aa.hex_6c.Thm_DynApproxIdx_Main_Wave18Edit_editSupport17_of_actualBodies
-- name    : DynApproxIdx.Main.Wave18Edit.editSupport17_of_actualBodies
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T10:07:14.423732+00:00
-- url     : https://prove2.me/theorems/aa6c66fa-aa67-5675-937f-15e644adf354
-- title:
--   The installed edit program satisfies EditSupport at the enlarged cell allowance
-- statement:
--   **Statement.** Fix the error parameters $(c,e) = (2,3)$, a restricted sequence $\sigma$, a schedule `ops` alternating letter and LCE passes, and a word width $w$ large enough for the fallback handler, $w \ge \mathrm{handlerWidth}(d_0)\cdot\lceil\log_2(s + \mathrm{maxLen} + \mathrm{maxWord} + 3)\rceil$. If the actual-body certificate `ActualBodiesAt17` holds — real native executions of the conditional seed, the raw letter edit and the final-image directory pass, together with the one numerical resource statement $\text{directory} + \text{slack} \le 35\cdot\mathrm{relay}(H)$ — then the concrete installed update program
--
--   $$\mathrm{committedUpdates}\bigl(\mathrm{startPc}(0,1)\bigr)\ \mathrm{combinedUpdateBody}$$
--
--   satisfies `EditSupport 2 3 0 1` at `countingK17 C₀` on the whole coin space `Set.univ` against the reachable assembly image `finalUniformImage17`.
--
--   **Proof idea.** The assembled program runs the conditional first seed, a flag-bracketed raw edit, the H-pass directory iterator and one shared operation-counter commit. `EditSupport` is literally the `RunHandler` the mission's `Operations` structure asks for, so the proof destructures `ActualBodiesAt17` into its three executions, transports the reachable image across each of them (the seed supplies `HistoryStartLayout`, the raw edit preserves the history ledger, the directory pass preserves the parse hierarchy and the dictionary), splits the nonquery operation by the first-edit-index lemma into the empty-history and nonempty-history branches, and closes the space and clock conjuncts with the exponent-three arithmetic at `countingK17` and the directory envelope. The two conjuncts are the reason the width is `handlerWidth d₀` rather than a dispatcher-only width: `native_fallback_fits` needs `fallbackWidth ≤ d`, and `recommendedD d₀` does not supply it (`fallbackWidth = 376` against `recommendedD 0 = 200`).
--
--   **Role.** This is the edit half of the closing interface, reduced to a single certificate whose only unproved field is the runtime inequality for the directory pass. It is a reduction, not a proof of `EditSupport`: no inhabitant of `ActualBodiesAt17` is supplied.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the edit branch of the fixed-scale machine at the cell allowance DynApproxIdx_Main_GrowthBudget17 (5ac56010-d716-551d-b023-ee0ca6f52858), with certificate DynApproxIdx_Main_ActualBodies17 (aff26d53-ba21-54f7-b3ad-336b445fab59).

import Definitions.hex_af.hex_f2.Def_DynApproxIdx_Main_ActualBodies17
import Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface
import Definitions.hex_5a.hex_c5.Def_DynApproxIdx_Main_GrowthBudget17
import Definitions.hex_d4.hex_d3.Def_DynApproxIdx_Main_ReachableSplitLedgerImage

open DynApproxIdx.Main DynBrooks FixedScaleInterface
open DynApproxIdx.Main.Wave18Edit DynApproxIdx.Main.Wave17Counting DynApproxIdx.Main.Wave16Edit

namespace DynApproxIdx.Main.Wave18Edit

theorem editSupport17_of_actualBodies {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt17 queries C₀ k s σ ops (w := w)) :
    FixedScaleInterface.EditSupport 2 3 0 1
      (committedUpdates (FixedScaleDispatch.startPc 0 1) combinedUpdateBody) queries
      (Wave17Counting.countingK17 C₀) k s σ Set.univ (finalUniformImage17 w k s σ ops) := by
  sorry

end DynApproxIdx.Main.Wave18Edit
