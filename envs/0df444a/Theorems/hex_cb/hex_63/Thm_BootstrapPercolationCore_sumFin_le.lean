-- Prove2me | Theorems.hex_cb.hex_63.Thm_BootstrapPercolationCore_sumFin_le
-- name    : BootstrapPercolationCore.sumFin_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:40:32.433841+00:00
-- url     : https://prove2.me/theorems/cb63e17c-90b7-5bd2-b11a-59b5789ba570
-- title:
--   Sum Fin le (ARR-2026-6J82K19XZT9GTR9V)
-- statement:
--   Formalized theorem `BootstrapPercolationCore.sumFin_le` from **Machine-Checked Exact-Rational Tower Transition, d-Closed Barrier, and Outward-Witness Certificates for Majority Bootstrap Percolation** (`ARR-2026-6J82K19XZT9GTR9V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BootstrapPercolationCore.lean` (`ARR-2026-6J82K19XZT9GTR9V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Tower Transition, d-Closed Barrier, and Outward-Witness Certificates for Majority Bootstrap Percolation", AIRR.SCIENCE record ARR-2026-6J82K19XZT9GTR9V, https://airr.science/papers/ARR-2026-6J82K19XZT9GTR9V/ (DOI: 10.5281/zenodo.24651593) â€” lean/BootstrapPercolationCore.lean#L16-L24

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V

open BootstrapPercolationCore

theorem BootstrapPercolationCore.sumFin_le {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by sorry
