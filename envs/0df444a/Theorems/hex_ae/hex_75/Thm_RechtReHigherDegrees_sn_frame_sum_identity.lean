-- Prove2me | Theorems.hex_ae.hex_75.Thm_RechtReHigherDegrees_sn_frame_sum_identity
-- name    : RechtReHigherDegrees.sn_frame_sum_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:27:27.986963+00:00
-- url     : https://prove2.me/theorems/ae75a7df-4e0f-5e97-9827-c1c57d66d99b
-- title:
--   Sn frame sum identity: Theorem 14: Exact S_n-equivariant frame sum identity: sum_{i=1}^n A_i(lam) = n * I_n
-- statement:
--   Theorem 14: Exact S_n-equivariant frame sum identity: sum_{i=1}^n A_i(lam) = n * I_n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.sn_frame_sum_identity` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L213-L217

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.sn_frame_sum_identity (n lam mu : Int) (hmu : (n - 2) * mu = n - lam) :
    n * (lam - 1) + n * ((n - 2) * mu) = n * (n - 1) := by sorry
