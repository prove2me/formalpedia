-- Prove2me | Theorems.hex_61.hex_39.Thm_HKOT23_BHH_backwardWindow_overlap
-- name    : HKOT23.BHH.backwardWindow_overlap
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:17:59.320156+00:00
-- url     : https://prove2.me/theorems/6139a735-a228-5846-b149-8103df7d27bf
-- title:
--   Multiplicity of consecutive backward windows
-- statement:
--   Let $N,w\in\mathbb N$ and $j\in\{0,\ldots,N-1\}$. Define the backward window at $i$ by $W_i=\{q<N:q\le i<q+w\}$. Then
--   $$\#\{i<N:j\in W_i\}\le w.$$
--   The assertion includes zero width and windows truncated at the beginning of the chain.
--
--   This counts how many local martingale estimates can contain a fixed difference term.
-- source:
--   Local proved source: [Solutions/HKOT23NachtergaeleWindows.lean, lines 15–32](/home/krivi/internship/lean/Solutions/HKOT23NachtergaeleWindows.lean:15) (source module Solutions.HKOT23NachtergaeleWindows). Local consecutive-window counting lemma for the Nachtergaele martingale criterion used in the BHH16 gap argument; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.backwardWindow_overlap (N width : ℕ) (j : Fin N) :
    (Finset.univ.filter (fun i => j ∈ HKOT23.BHH.backwardWindow N width i)).card ≤ width := by sorry
