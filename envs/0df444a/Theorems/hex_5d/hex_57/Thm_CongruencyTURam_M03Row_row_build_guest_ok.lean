-- Prove2me | Theorems.hex_5d.hex_57.Thm_CongruencyTURam_M03Row_row_build_guest_ok
-- name    : CongruencyTURam.M03Row.row_build_guest_ok
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:46.805773+00:00
-- url     : https://prove2.me/theorems/5d57dc93-4ea9-5da4-a1a5-718935e1e5a5
-- title:
--   Verification of Layer 3 primal-box RAM builders (Ap, hp, and column sums)
-- statement:
--   Verifies the three structured RAM kernels buildApStmt, buildHpStmt, and buildColSumStmt that materialize boxA T, boxH T b U, and the column sums of boxA T in host memory with exact cost, frame, and register-magnitude bounds.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath
import Definitions.hex_e5.hex_1a.Def_CongruencyTU_M03ValueSpec
import Definitions.hex_8a.hex_40.Def_CongruencyTU_M03RowRam

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam CongruencyTURam.M03Layout CongruencyTURam.M03Row
set_option autoImplicit false

theorem CongruencyTURam.M03Row.row_build_guest_ok :
    (∀ {B : ℤ} {k n : ℕ} {Y : RowLay k n} {T : Matrix (Fin k) (Fin n) ℤ} {r : ℕ → ℤ},
      Bounded B r → RowConsts Y r → MatAt r Y.baseT 1 T →
      0 ≤ B → (1 : ℤ) ≤ B → (Y.baseAp : ℤ) + (Y.rp * Y.Np : ℕ) ≤ B →
      Runs (Bounded B) buildApStmt r
        (fun r' => Bounded B r' ∧ MatAt r' Y.baseAp 1 (boxA T) ∧
          ∀ y, (y < 50 ∨ (60 < y ∧ (y < Y.baseAp ∨ Y.baseAp + Y.rp * Y.Np ≤ y))) → r' y = r y)
        (Y.rp * (Y.Np * 19 + 6) + 5)) ∧
    (∀ {B : ℤ} {k n : ℕ} {Y : RowLay k n} {T : Matrix (Fin k) (Fin n) ℤ}
      {b : Fin k → ℤ} {U : ℤ} {r : ℕ → ℤ},
      Bounded B r → RowConsts Y r → r 19 = U → 0 ≤ U →
      MatAt r Y.baseT 1 T → ArrayAt r Y.baseB 1 b → (∀ r' j', |T r' j'| ≤ 1) →
      0 ≤ B → (1 : ℤ) ≤ B → (Y.baseHp : ℤ) + Y.rp ≤ B →
      (∀ r' : Fin k, |b r'| + (n : ℤ) * U ≤ B) → 2 * U ≤ B →
      Runs (Bounded B) buildHpStmt r
        (fun r' => Bounded B r' ∧ ArrayAt r' Y.baseHp 1 (boxH T b U) ∧
          ∀ y, (y < 50 ∨ (59 < y ∧ (y < Y.baseHp ∨ Y.baseHp + Y.rp ≤ y))) → r' y = r y)
        (k * (n * 6 + 16) + n * 7 + 8)) ∧
    (∀ {B : ℤ} {k n : ℕ} {Y : RowLay k n} {Ap : Matrix (Fin Y.rp) (Fin Y.Np) ℤ} {r : ℕ → ℤ},
      Bounded B r → RowConsts Y r → MatAt r Y.baseAp 1 Ap → (∀ i j, |Ap i j| ≤ 1) →
      0 ≤ B → (1 : ℤ) ≤ B → (Y.baseCS : ℤ) + Y.Np ≤ B →
      Runs (Bounded B) buildColSumStmt r
        (fun r' => Bounded B r' ∧
          ArrayAt r' Y.baseCS 1 (fun j : Fin Y.Np => ∑ l : Fin Y.rp, Ap l j) ∧
          ∀ y, (y < 50 ∨ (59 < y ∧ (y < Y.baseCS ∨ Y.baseCS + Y.Np ≤ y))) → r' y = r y)
        (Y.Np * (Y.rp * 8 + 10) + 4)) := by sorry
