-- Prove2me | Theorems.hex_ce.hex_74.Thm_DynApproxIdx_Main_native_compress_substring_fringes
-- name    : DynApproxIdx.Main.native_compress_substring_fringes
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:35:13.029041+00:00
-- url     : https://prove2.me/theorems/ce7495b9-a9e0-5a9c-bffb-d2c1f14a4f46
-- title:
--   The word RAM computes the exact two-fringe substring compression step
-- statement:
--   Given stored left and right fringe descriptors and two optional boundary symbols in the fragment-split registers, one RAM subprogram returns precisely the substring view's compressed fringe under either a run pass or a half pass. Its time and allocation depend on the compact input count and the current shared vocabulary size. It returns canonical names, raw spelling widths and the preserved vocabulary prefix. The bounds include formation of its own pass input and every word-RAM step.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-fringe substring views and shared run/half recompression.

import Definitions.hex_2e.hex_5a.Def_DynApproxIdx_Main_NativeSubstringCompression

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeSubstringCompression

theorem native_compress_substring_fringes : Kernel ∧ Meaning ∧ Physical := by sorry
end DynApproxIdx.Main
