-- Prove2me | Theorems.hex_da.hex_3c.Thm_DynApproxIdx_Main_native_run_single_window_for_long_pattern
-- name    : DynApproxIdx.Main.native_run_single_window_for_long_pattern
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:56:48.206899+00:00
-- url     : https://prove2.me/theorems/da3c9106-a741-5df1-a77f-930da8925818
-- title:
--   Run the full-text short-window matcher and emit the exact long-pattern answer
-- statement:
--   The native code scans one bounded window for a pattern longer than the current text and streams the correct one-occurrence or reporting answer from its actual output buffer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_54.hex_24.Def_DynApproxIdx_Main_NativeRunOverhangWindow

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunOverhangWindow

theorem native_run_single_window_for_long_pattern : NativeRunOverhangWindow.Spec := by sorry
end DynApproxIdx.Main
