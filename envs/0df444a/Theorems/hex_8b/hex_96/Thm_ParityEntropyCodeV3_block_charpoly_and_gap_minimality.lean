-- Prove2me | Theorems.hex_8b.hex_96.Thm_ParityEntropyCodeV3_block_charpoly_and_gap_minimality
-- name    : ParityEntropyCodeV3.block_charpoly_and_gap_minimality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:52:58.436325+00:00
-- url     : https://prove2.me/theorems/8b96fcb2-1f9a-5694-9015-f3fd55bfeb26
-- title:
--   Block charpoly and gap minimality: (1.6) Exact block discriminant identity and minimum-rate singleton minimality:
-- statement:
--   (1.6) Exact block discriminant identity and minimum-rate singleton minimality:
--       For any subset rate sum a with 0 < m <= a <= R - m and |p| < q:
--       (i)  (R - 2a)^2 q^2 + 4 p^2 a(R - a) = R^2 q^2 - 4(q^2 - p^2) a(R - a);
--       (ii) a(R - a) >= m(R - m) with equality iff a = m or a = R - m;
--       (iii) Block discriminant Delta(a) <= Delta(m) with equality iff a = m or a = R - m,
--             proving lambda_-(a) >= lambda_-(m) = gap_rho(t) uniquely at minimum-rate singletons.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.block_charpoly_and_gap_minimality` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L492-L528

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.block_charpoly_and_gap_minimality (R m a q p : Int)
    (hm_lo : m ≤ a) (hm_hi : a ≤ R - m) (hpq : p * p < q * q) :
    ((R - 2 * a) * (R - 2 * a) * (q * q) + 4 * (p * p) * a * (R - a) =
        R * R * (q * q) - 4 * (q * q - p * p) * a * (R - a)) ∧
    (a * (R - a) ≥ m * (R - m)) ∧
    (a * (R - a) = m * (R - m) ↔ (a = m ∨ a = R - m)) ∧
    ((R - 2 * a) * (R - 2 * a) * (q * q) + 4 * (p * p) * a * (R - a) ≤
        (R - 2 * m) * (R - 2 * m) * (q * q) + 4 * (p * p) * m * (R - m)) := by sorry
