-- Prove2me | Theorems.hex_a2.hex_b7.Thm_AlonTarsiOhbaExtremal_sum_mul_pred
-- name    : AlonTarsiOhbaExtremal.sum_mul_pred
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:44:13.81719+00:00
-- url     : https://prove2.me/theorems/a2b7dfec-54e8-53fc-89c2-ed0fce54f613
-- title:
--   Sum mul pred: Exact identity: sum of (m_i - 1) * (m_j - 1) over j != i equals (m_i - 1) * (sum m_j - len)
-- statement:
--   Exact identity: sum of (m_i - 1) * (m_j - 1) over j != i equals (m_i - 1) * (sum m_j - len).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.sum_mul_pred` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L41-L61

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.sum_mul_pred (a : Nat) (ms : List Nat) (hpos : ∀ m ∈ ms, 1 ≤ m) :
    (ms.map (fun m => a * (m - 1))).sum = a * (ms.sum - ms.length) := by sorry
