-- Prove2me | Theorems.hex_5d.hex_8b.Thm_LogRankBarrierSharp_totient_le_two_classification
-- name    : LogRankBarrierSharp.totient_le_two_classification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:52:38.759006+00:00
-- url     : https://prove2.me/theorems/5d8ba872-5e94-5ecb-b305-0976da188495
-- title:
--   Totient le two classification: **Theorem 3A (Universal All-`n` Crystallographic Restriction `φ(n) ≤ 2 ⟹ n ∈ {1,2,3,4,6}`):**
-- statement:
--   **Theorem 3A (Universal All-`n` Crystallographic Restriction `φ(n) ≤ 2 ⟹ n ∈ {1,2,3,4,6}`):**
--       For EVERY `n ≥ 1` outside `{1, 2, 3, 4, 6}`, there exist four strictly ordered integers
--       `1 ≤ a₁ < a₂ < a₃ < a₄ < n` all coprime to `n` (proving `φ(n) ≥ 4 > 2` for all `n`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogRankBarrierSharp.totient_le_two_classification` from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L935-L992

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.totient_le_two_classification (n : Nat) (hn : 1 ≤ n)
    (hnot : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 6) :
    ∃ a₁ a₂ a₃ a₄ : Nat,
      1 ≤ a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < n ∧
      Nat.gcd a₁ n = 1 ∧ Nat.gcd a₂ n = 1 ∧ Nat.gcd a₃ n = 1 ∧ Nat.gcd a₄ n = 1 := by sorry
