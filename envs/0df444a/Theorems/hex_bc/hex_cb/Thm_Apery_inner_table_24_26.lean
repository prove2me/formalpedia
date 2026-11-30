-- Prove2me | Theorems.hex_bc.hex_cb.Thm_Apery_inner_table_24_26
-- name    : Apery.inner_table_24_26
-- status  : Proved
-- author  : @tomasz
-- created : 2026-10-12T19:12:30.718466+00:00
-- url     : https://prove2.me/theorems/bccb819f-28e3-4ee0-a277-b0697c2c40da
-- title:
--   Inner table pieces 24-26: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ on $t_i \le x < t_{i+1}$
-- statement:
--   On the pieces 24 to 26 of the 125-piece inner grid on $[3, 20]$, the continuous inner profile agrees with the affine table: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ for $t_i \le x < t_{i+1}$. These are the generated lemmas `inPiece_24`...`inPiece_26` of `Apery/Growth/InnerTable.lean`, assembled as a block (the certificate is split into size-limited blocks for the platform compile budget). **Formalization Note** `tIn`, `kIn`, `gIn`, `Ein` are the platform definitions.
-- source:
--   https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Growth/InnerTable.lean

import Mathlib
import Definitions.hex_a4.hex_c6.Def_Zeta5_SourceGrowthTables

open Finset

namespace Apery

theorem inner_table_24_26 : ∀ i, 24 ≤ i → i < 27 → ∀ x ∈ Set.Ico (tIn i) (tIn (i + 1)), Ein x (kIn i) = gIn i x := by
  sorry

end Apery
