-- Prove2me | Theorems.hex_a3.hex_f4.Thm_Apery_inner_table_0_5
-- name    : Apery.inner_table_0_5
-- status  : Proved
-- author  : @tomasz
-- created : 2026-10-12T17:46:22.467871+00:00
-- url     : https://prove2.me/theorems/a3f415b1-9c90-447d-aaa9-e9805fdc4140
-- title:
--   Inner table pieces 0-5: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ on $t_i \le x < t_{i+1}$
-- statement:
--   On the pieces 0 to 5 of the 125-piece inner grid on $[3, 20]$ (the zeros of the fractional parts $\{x\}$, $\{\alpha x\}$, $\{2\lambda x\}$, concatenated), the continuous inner profile agrees with the affine table: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ for $t_i \le x < t_{i+1}$. These are the generated lemmas `inPiece_0`...`inPiece_5` of `Apery/Growth/InnerTable.lean`, assembled as a block (the 125-piece certificate is split into size-limited blocks for the platform compile budget). **Formalization Note** `tIn`, `kIn`, `gIn`, `Ein` are the platform definitions.
-- source:
--   https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Growth/InnerTable.lean

import Mathlib
import Definitions.hex_a4.hex_c6.Def_Zeta5_SourceGrowthTables

open Finset

namespace Apery

theorem inner_table_0_5 : ∀ i, 0 ≤ i → i < 6 → ∀ x ∈ Set.Ico (tIn i) (tIn (i + 1)), Ein x (kIn i) = gIn i x := by
  sorry

end Apery
