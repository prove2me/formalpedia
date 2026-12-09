-- Prove2me | Theorems.hex_69.hex_90.Thm_HKOT23_FiniteDecoder_rounded_walk_batch_arithmetic_trace
-- name    : HKOT23.FiniteDecoder.rounded_walk_batch_arithmetic_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:14:37.92276+00:00
-- url     : https://prove2.me/theorems/69907422-14ae-52b4-829d-be11fc58bc49
-- title:
--   Safe arithmetic program for the rounded HKOT batch matrix
-- statement:
--   From signed flag registers encoding the random walk and measured basis outcome, compile the exact integer walk products, evaluate each selected projector with signed fixed-point rounding, and sum all entries into the centered batch matrix. Every scratch word is bounded, all input registers are retained and the length is explicitly bounded.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic
open QAlgorithms

theorem HKOT23.FiniteDecoder.rounded_walk_batch_arithmetic_trace (b L h m : ℕ) (num : Qubits h → Section5IntegerMatrix (2^b))
    (loc : Fin m → Fin L → Fin h → ℕ) (bits : Fin m → Fin b → ℕ)
    (ar ai : Fin (2^b) → Fin (2^b) → ℕ)
    (r zero scale den mult offset S D C O w : ℕ)
    (hz : zero < r) (hs : scale < r) (hd : den < r) (hc : mult < r) (ho : offset < r)
    (hA : ∀ i j, ar i j < r ∧ ai i j < r)
    (hloc : ∀ t j i, loc t j i < r) (hbits : ∀ t i, bits t i < r)
    (hnum : ∀ b' i j, ((num b').re i j).natAbs ≤ 5 ∧ ((num b').im i j).natAbs ≤ 5) :
    let d := 2^b
    let M := (10*d)^L
    let G := S*(2*(M*M))
    5 < 2^w → M < 2^w → 2*(M*M) < 2^w → G+1 < 2^w → 2*D ≤ 2^w →
    m*G < 2^w → C*(m*G)+O < 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → Fin d → ℕ),
      code.length ≤ m*(L*2*d*d*(2*2^h)+9*d^3*L+26*d*d)+2*d*d*(m+2) ∧
        (∀ i j, ore i j < r+code.length ∧ oim i j < r+code.length) ∧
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
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∀ i j, run u code (ore i j) = u mult*(∑ t, R t false i j) + (if i=j then u offset else 0) ∧
            run u code (oim i j) = u mult*(∑ t, R t true i j) := by
  sorry
