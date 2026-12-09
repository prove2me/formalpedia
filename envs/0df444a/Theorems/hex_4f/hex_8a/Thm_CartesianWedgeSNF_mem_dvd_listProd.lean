-- Prove2me | Theorems.hex_4f.hex_8a.Thm_CartesianWedgeSNF_mem_dvd_listProd
-- name    : CartesianWedgeSNF.mem_dvd_listProd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:20:52.375861+00:00
-- url     : https://prove2.me/theorems/4f8ac8c7-9b29-5186-8e8f-23eee03f6f36
-- title:
--   Mem dvd list Prod (ARR-2026-0VV665Y7NH9J9VK6)
-- statement:
--   Formalized theorem `CartesianWedgeSNF.mem_dvd_listProd` from **Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ... [] G_d** (`ARR-2026-0VV665Y7NH9J9VK6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CartesianWedgeSNFCore.lean` (`ARR-2026-0VV665Y7NH9J9VK6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ..", AIRR.SCIENCE record ARR-2026-0VV665Y7NH9J9VK6, https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/ â€” src/lean/CartesianWedgeSNFCore.lean#L120-L129

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem CartesianWedgeSNF.mem_dvd_listProd : ∀ (ns : List Nat) (x : Nat), x ∈ ns -> x ∣ listProd ns := by sorry
