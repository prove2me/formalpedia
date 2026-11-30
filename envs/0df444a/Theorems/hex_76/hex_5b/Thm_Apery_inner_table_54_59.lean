-- Prove2me | Theorems.hex_76.hex_5b.Thm_Apery_inner_table_54_59
-- name    : Apery.inner_table_54_59
-- status  : Proved
-- author  : @tomasz
-- created : 2026-10-12T17:45:49.993287+00:00
-- url     : https://prove2.me/theorems/765bfe5e-989a-4d82-bbfe-9100a460920a
-- title:
--   Inner table pieces 54-59: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ on $t_i \le x < t_{i+1}$
-- statement:
--   On the pieces 54 to 59 of the 125-piece inner grid on $[3, 20]$ (the zeros of the fractional parts $\{x\}$, $\{\alpha x\}$, $\{2\lambda x\}$, concatenated), the continuous inner profile agrees with the affine table: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ for $t_i \le x < t_{i+1}$. These are the generated lemmas `inPiece_54`...`inPiece_59` of `Apery/Growth/InnerTable.lean`, assembled as a block (the 125-piece certificate is split into size-limited blocks for the platform compile budget). **Formalization Note** `tIn`, `kIn`, `gIn`, `Ein` are the platform definitions.
-- source:
--   https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Growth/InnerTable.lean

import Mathlib
import Definitions.hex_a4.hex_c6.Def_Zeta5_SourceGrowthTables

open Finset

namespace Apery

theorem inner_table_54_59 : ∀ i, 54 ≤ i → i < 60 → ∀ x ∈ Set.Ico (tIn i) (tIn (i + 1)), Ein x (kIn i) = gIn i x := by
  sorry

end Apery
