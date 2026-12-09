-- Prove2me | Theorems.hex_6b.hex_f5.Thm_HKOT23_FiniteDecoder_rounded_batch_power_arithmetic_trace
-- name    : HKOT23.FiniteDecoder.rounded_batch_power_arithmetic_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:28:17.988504+00:00
-- url     : https://prove2.me/theorems/6bf5a72b-2db7-5871-aa3c-7a2e893f85ba
-- title:
--   Exact finite HKOT batch and matrix-power column
-- statement:
--   A single safe program reconstructs the rational walk, rounds the projector entries, forms the integer centered batch matrix, and computes an exact maximum-score column of its integer power. The result gives bounds for both the schedule and output words.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Theorems.hex_d6.hex_d2.Thm_HKOT23_FiniteDecoder_power_and_max_score_arithmetic_trace
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic
open QAlgorithms
open QAlgorithms

open Classical in
theorem HKOT23.FiniteDecoder.rounded_batch_power_arithmetic_trace (b L h m : ℕ) (num : Qubits h → Section5IntegerMatrix (2^b))
    (loc : Fin m → Fin L → Fin h → ℕ) (bits : Fin m → Fin b → ℕ)
    (ar ai : Fin (2^b) → Fin (2^b) → ℕ)
    (r zero scale den mult offset S D C O w v : ℕ)
    (hz : zero < r) (hs : scale < r) (hd : den < r) (hc : mult < r) (ho : offset < r)
    (hA : ∀ i j, ar i j < r ∧ ai i j < r)
    (hloc : ∀ t j i, loc t j i < r) (hbits : ∀ t i, bits t i < r)
    (hnum : ∀ b' i j, ((num b').re i j).natAbs ≤ 5 ∧ ((num b').im i j).natAbs ≤ 5) :
    let d := 2^b
    let M := (10*d)^L
    let G := S*(2*(M*M))
    let B := C*(m*G)+O
    let P := (2*d*B)^v
    0 < B → 5 < 2^w → M < 2^w → 2*(M*M) < 2^w → G+1 < 2^w → 2*D ≤ 2^w →
    m*G < 2^w → B < 2^w → P < 2^w → 2*((2*d)*(P*P)) < 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ m*(L*2*d*d*(2*2^h)+9*d^3*L+26*d*d)+2*d*d*(m+2) +
        (9*d^3*v + d*(4*d) + (2*d+3)*d) ∧
        (∀ i, ore i < r+code.length ∧ oim i < r+code.length) ∧
        ∀ u : ℕ → ℤ, u zero = 0 →
          (∀ i j, u (ar i j) = (Section5IntegerMatrix.one d).re i j ∧
            u (ai i j) = (Section5IntegerMatrix.one d).im i j) →
          (u scale).natAbs ≤ S → 0 < u den → (u den).natAbs ≤ D →
          (u mult).natAbs ≤ C → (u offset).natAbs ≤ O →
          let R (t : Fin m) (imag : Bool) (x y : Fin d) :=
            let W := (List.ofFn (fun j : Fin L => num (fun i => decide (u (loc t j i)<0)))).foldl
              (fun A B => B.mul A) (Section5IntegerMatrix.one (2^b))
            let k := bitsEquivFin b (fun i => decide (u (bits t i)<0))
            let a := if imag then W.im x k*W.re y k-W.re x k*W.im y k
              else W.re x k*W.re y k+W.im x k*W.im y k
            if a < 0 then -(u scale*(-a)/u den) else u scale*a/u den
          let T : Section5IntegerMatrix d :=
            ⟨fun i j => u mult*(∑ t, R t false i j) + (if i=j then u offset else 0),
              fun i j => u mult*(∑ t, R t true i j)⟩
          let Y := T.power v
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∃ j : Fin d, (∀ k, Y.columnScore k ≤ Y.columnScore j) ∧
            ∀ i, (run u code (ore i) = Y.re i j ∧ run u code (oim i) = Y.im i j) ∧
              (Y.re i j).natAbs ≤ P ∧ (Y.im i j).natAbs ≤ P := by sorry
