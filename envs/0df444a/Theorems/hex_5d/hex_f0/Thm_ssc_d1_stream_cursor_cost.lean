-- Prove2me | Theorems.hex_5d.hex_f0.Thm_ssc_d1_stream_cursor_cost
-- name    : ssc_d1_stream_cursor_cost
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:47.122512+00:00
-- url     : https://prove2.me/theorems/5df09c4a-e8a7-5649-90b4-b58dd48c3a45
-- title:
--   Time to enumerate the affordable mode tuples
-- statement:
--   The number of visited prefixes satisfies the per-depth exponential estimate at the precision used by the actual cursor.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_2b.hex_b6.Def_SscNodeDimensions
import Definitions.hex_bc.hex_af.Def_SscModeCursor

open Ssc Ssc.D1

theorem ssc_d1_stream_cursor_cost (M a u p : ℕ) (i : Fin a) (hp : 0<p) (hu : 0<u)
    (room : packetCopies M a*4096^a*2^a≤3*M) (precision : u*p≤41*M*2^(a-i.val)) :
    let count := NodeDimensions.count M a i.val p
    let ts := GlobalModeTape.tiers count p
    count≤3*M*p ∧ (exponentLists ts (p-1)).length≤prefixCount ts (p-1) ∧
      (prefixCount ts (p-1):ℝ)≤((count:ℝ)+1)*Real.exp ((1+∑' h : ℕ,1/((h:ℝ)+1)^2)*(16*(M:ℝ)/Real.sqrt u)) := by sorry
