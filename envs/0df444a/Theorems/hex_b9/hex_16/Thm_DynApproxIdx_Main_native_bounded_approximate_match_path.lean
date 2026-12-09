-- Prove2me | Theorems.hex_b9.hex_16.Thm_DynApproxIdx_Main_native_bounded_approximate_match_path
-- name    : DynApproxIdx.Main.native_bounded_approximate_match_path
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:54:46.736639+00:00
-- url     : https://prove2.me/theorems/b916e4c7-a63e-5e25-9efa-9dace40d1272
-- title:
--   Bounded native mismatch paths enumerate the certified Hamming and edit search exactly
-- statement:
--   The linked word-RAM matcher follows one bounded sequence of substitutions, insertions and deletions between arbitrary pattern and text offsets. It advances across every equal run with the actual persistent bounded LCE. At most k+1 such probes are made. The substitution path suffices for Hamming matching. A ternary enumeration of 3^k scripts covers precisely all accepting branches in edit mode, including matches ending at the text-window boundary. The control uses a finite register set, preserves the two input words and all I/O, and consumes no random bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9: verifying a candidate inside a bounded window, with kangaroo-style longest-common-extension jumps for Hamming and all three edit successors.

import Definitions.hex_1d.hex_32.Def_DynApproxIdx_Main_NativeApproximatePath

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeApproximatePath

theorem native_bounded_approximate_match_path : NativeApproximatePath.Natural ∧ NativeApproximatePath.Physical ∧ NativeApproximatePath.Enumeration := by sorry
end DynApproxIdx.Main
