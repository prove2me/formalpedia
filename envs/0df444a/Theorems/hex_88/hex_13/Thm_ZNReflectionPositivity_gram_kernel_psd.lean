-- Prove2me | Theorems.hex_88.hex_13.Thm_ZNReflectionPositivity_gram_kernel_psd
-- name    : ZNReflectionPositivity.gram_kernel_psd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:20:18.421922+00:00
-- url     : https://prove2.me/theorems/88133970-4c65-5537-ac7d-9fde1f0c4610
-- title:
--   Gram kernel psd: Theorem 2 (Exact Factorized Gram-Kernel Positive Semidefiniteness):
-- statement:
--   Theorem 2 (Exact Factorized Gram-Kernel Positive Semidefiniteness):
--       If K(x,y) = sum_a c_a phi_a(x) phi_a(y) with c_a >= 0, then Q_K(F) >= 0 for all F.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ZNReflectionPositivity.gram_kernel_psd` from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L122-L162

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.gram_kernel_psd (n m : Nat) (c : Fin m → Int) (phi : Fin m → Fin n → Int)
    (hc : ∀ a, 0 ≤ c a) (F : Fin n → Int) :
    0 ≤ quadForm n (fun x y => sumFin m (fun a => c a * phi a x * phi a y)) F := by sorry
