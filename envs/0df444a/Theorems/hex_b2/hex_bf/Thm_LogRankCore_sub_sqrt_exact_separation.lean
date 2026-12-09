-- Prove2me | Theorems.hex_b2.hex_bf.Thm_LogRankCore_sub_sqrt_exact_separation
-- name    : LogRankCore.sub_sqrt_exact_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:10:34.00651+00:00
-- url     : https://prove2.me/theorems/b2bfc3cc-cec9-5710-ae2e-6528f1168163
-- title:
--   Sub sqrt exact separation: Theorem 4 (Universal Sub-Square-Root vs Square-Root Separation in Exact Integer Arithmetic):
-- statement:
--   Theorem 4 (Universal Sub-Square-Root vs Square-Root Separation in Exact Integer Arithmetic):
--       For any integer base scale parameter m >= 2 and positive integer exponent shift delta >= 1
--       with denominator Q >= 2*delta + 1 (i.e. 2*delta < Q), let r = m^(2*Q). Then:
--         r^(1/2) = m^Q, while r^(1/2 - delta/(2*Q)) = m^(Q - delta),
--       and the strict multiplicative speedup factor satisfies:
--         m^(Q - delta) * m^delta = m^Q  with  m^(Q - delta) < m^Q!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogRankCore.sub_sqrt_exact_separation` from `lean/LogRankCore.lean` (`ARR-2026-16CA0GVRBP95WSCZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact-Rational Certificates for Google Research Cogentic's O(r^(1/2 - 5e-6)) Log-Rank Conjecture Proof", AIRR.SCIENCE record ARR-2026-16CA0GVRBP95WSCZ, https://airr.science/papers/ARR-2026-16CA0GVRBP95WSCZ/ (DOI: 10.5281/zenodo.24645650) â€” lean/LogRankCore.lean#L182-L202

import Definitions.hex_ed.hex_ff.Def_LogRankCore_95WSCZ

open LogRankCore

theorem LogRankCore.sub_sqrt_exact_separation (m Q delta : Nat) (hm : 2 ≤ m) (hd : 1 ≤ delta) (hQ : 2 * delta < Q) :
    m ^ (Q - delta) * m ^ delta = m ^ Q ∧ m ^ (Q - delta) < m ^ Q := by sorry
