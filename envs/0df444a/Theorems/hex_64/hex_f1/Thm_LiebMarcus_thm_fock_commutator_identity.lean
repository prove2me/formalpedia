-- Prove2me | Theorems.hex_64.hex_f1.Thm_LiebMarcus_thm_fock_commutator_identity
-- name    : LiebMarcus.thm_fock_commutator_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:37:53.182353+00:00
-- url     : https://prove2.me/theorems/64f161a9-147a-519a-89bd-a02c52f4a620
-- title:
--   Thm fock commutator identity: Exact Bargmann-Fock commutator shell identity:
-- statement:
--   Exact Bargmann-Fock commutator shell identity:
--       sum_{k=0}^{q} (k+1)! a_k = sum_{k=0}^{q} k! a_k + sum_{k=0}^{q} k * k! a_k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_fock_commutator_identity` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L151-L173

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_fock_commutator_identity (q : Nat) (a : Nat → Nat) :
    sumRange (fun k => fact (k + 1) * a k) (q + 1) =
    sumRange (fun k => fact k * a k) (q + 1) +
    sumRange (fun k => k * fact k * a k) (q + 1) := by sorry
