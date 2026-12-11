-- Prove2me | Theorems.hex_b9.hex_53.Thm_OV96_compound_diag_offdiag_pascal
-- name    : OV96.compound_diag_offdiag_pascal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:12:36.773008+00:00
-- url     : https://prove2.me/theorems/b95395fc-2fd4-5079-8d6e-cde1a3059b60
-- title:
--   Compound diag offdiag pascal: Diagonal vs off-diagonal incidence identity in M_{m,r}(B):
-- statement:
--   Diagonal vs off-diagonal incidence identity in M_{m,r}(B):
--       C(m-1, r-1) = C(m-2, r-1) + C(m-2, r-2) for all m >= 2, r >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV96.compound_diag_offdiag_pascal` from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L210-L214

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.compound_diag_offdiag_pascal (m r : Nat) :
    choose (m + 1) (r + 1) = choose m (r + 1) + choose m r := by sorry
