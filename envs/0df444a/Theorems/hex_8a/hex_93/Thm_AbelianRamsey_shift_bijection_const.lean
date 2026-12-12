-- Prove2me | Theorems.hex_8a.hex_93.Thm_AbelianRamsey_shift_bijection_const
-- name    : AbelianRamsey.shift_bijection_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:17:31.694235+00:00
-- url     : https://prove2.me/theorems/8a934cb3-91c3-506e-b4a4-cc0e542bad04
-- title:
--   Shift bijection const: **Theorem 3.3 (Shift-Bijection Lemma on `Z/rZ`):**
-- statement:
--   **Theorem 3.3 (Shift-Bijection Lemma on `Z/rZ`):**
--       If `x ↦ (x + eps x) % r` with `eps x ∈ {0, 1}` is injective on `{0, ..., r - 1}`,
--       then `eps` is constant on `{0, ..., r - 1}`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.shift_bijection_const` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L317-L367

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.shift_bijection_const (r : Nat) (hr : 2 ≤ r) (eps : Nat → Bool)
    (hinj : ∀ x y, x < r → y < r →
      (x + if eps x then 1 else 0) % r = (y + if eps y then 1 else 0) % r → x = y) :
    ∀ x y, x < r → y < r → eps x = eps y := by sorry
