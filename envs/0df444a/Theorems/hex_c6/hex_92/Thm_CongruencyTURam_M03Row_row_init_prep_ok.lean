-- Prove2me | Theorems.hex_c6.hex_92.Thm_CongruencyTURam_M03Row_row_init_prep_ok
-- name    : CongruencyTURam.M03Row.row_init_prep_ok
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:46.773049+00:00
-- url     : https://prove2.me/theorems/c69240cc-ebb7-564e-885f-4642ddae1fe6
-- title:
--   Verification of Layer 3 input unpacking and primal-box preparation
-- statement:
--   Verifies rowInitStmt (prologue, layout constants, and unpacking T, b, c) and rowPrepStmt (computing Wb, U, rowPerturb c, boxA T, boxH T b U, column sums, and ZeroAbove Y.base0).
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

theorem CongruencyTURam.M03Row.row_init_prep_ok :
    (∀ {B : ℤ} {k n : ℕ} {Y : RowLay k n}
      {T : Matrix (Fin k) (Fin n) ℤ} {b : Fin k → ℤ} {c : Fin n → ℤ},
      Bounded B (initState ([(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec c)).reg →
      0 ≤ B → (Y.base0 : ℤ) ≤ B → (Y.lenJd : ℤ) ≤ B →
      let J := [(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec c
      Runs (Bounded B) rowInitStmt (initState J).reg
        (fun r' => Bounded B r' ∧ RowConsts Y r' ∧
          MatAt r' Y.baseT 1 T ∧ ArrayAt r' Y.baseB 1 b ∧ ArrayAt r' Y.baseC 1 c ∧
          ZeroAbove r' Y.baseU)
        ((prologueList 63 6 2).length + 49 + Y.L * 10)) ∧
    (∀ {B : ℤ} {k n : ℕ} {Y : RowLay k n}
      {T : Matrix (Fin k) (Fin n) ℤ} {b : Fin k → ℤ} {c : Fin n → ℤ} {r : ℕ → ℤ},
      T.IsTotallyUnimodular → (∀ j, |c j| ≤ 1) →
      Bounded B r → RowConsts Y r →
      MatAt r Y.baseT 1 T → ArrayAt r Y.baseB 1 b → ArrayAt r Y.baseC 1 c →
      ZeroAbove r Y.baseU →
      0 ≤ B → (Y.base0 : ℤ) ≤ B → (2 : ℤ) ^ (n + 2) ≤ B →
      (let Wb := Finset.univ.sup fun i : Fin k => (b i).natAbs
       (Y.rp : ℤ) * (((1 + n * n + 2 * n : ℕ) : ℤ) * (Wb : ℤ)) ≤ B) →
      let Wb := Finset.univ.sup fun i : Fin k => (b i).natAbs
      let U : ℤ := (n : ℤ) * (Wb : ℤ)
      Runs (Bounded B) rowPrepStmt r
        (fun r' => Bounded B r' ∧ RowConsts Y r' ∧
          r' 18 = (Wb : ℤ) ∧ r' 19 = U ∧ r' 20 = ∑ i : Fin Y.rp, (-boxH T b U) i ∧
          ArrayAt r' Y.baseU 1 (rowPerturb c) ∧
          MatAt r' Y.baseAp 1 (boxA T) ∧
          ArrayAt r' Y.baseHp 1 (boxH T b U) ∧
          ArrayAt r' Y.baseCS 1 (fun j : Fin Y.Np => ∑ l : Fin Y.rp, boxA T l j) ∧
          ZeroAbove r' Y.base0)
        (rowPrepCost Y)) := by sorry
