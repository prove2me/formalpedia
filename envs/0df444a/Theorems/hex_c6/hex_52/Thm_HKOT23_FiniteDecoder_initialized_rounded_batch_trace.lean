-- Prove2me | Theorems.hex_c6.hex_52.Thm_HKOT23_FiniteDecoder_initialized_rounded_batch_trace
-- name    : HKOT23.FiniteDecoder.initialized_rounded_batch_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:17:38.130244+00:00
-- url     : https://prove2.me/theorems/c652b8fc-f400-53cc-8abc-95b3a21a9148
-- title:
--   Initialized HKOT integer program with offset-binary output
-- statement:
--   Starting from input flags, the signed-word program initializes constants, computes a rounded HKOT batch matrix and its power, and returns exactly a maximum-score column in offset encoding.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_6b.hex_f5.Thm_HKOT23_FiniteDecoder_rounded_batch_power_arithmetic_trace
import Theorems.hex_ae.hex_4f.Thm_HKOT23_FiniteDecoder_constant_word_prelude
import Theorems.hex_cb.hex_f1.Thm_HKOT23_FiniteDecoder_offset_word_columns
open QAlgorithms Section5Verified.HermiteArithmetic

open Classical in
theorem HKOT23.FiniteDecoder.initialized_rounded_batch_trace (N b L h hb f v w : ℕ)
    (num : Qubits h → Section5IntegerMatrix (2^b))
    (loc : Fin (2^hb) → Fin L → Fin h → Fin N) (bits : Fin (2^hb) → Fin b → Fin N)
    (hnum : ∀ s i j, ((num s).re i j).natAbs ≤ 5 ∧ ((num s).im i j).natAbs ≤ 5) :
    let d : ℕ := 2^b
    let m : ℕ := 2^hb
    let M : ℕ := (10*d)^L
    let S : ℕ := 2^f
    let D : ℕ := 5^(2*L)
    let O : ℕ := 2^(f+hb)
    let G : ℕ := S*(2*(M*M))
    let B : ℕ := (d+1)*(m*G)+O
    let P : ℕ := (2*d*B)^v
    let bias : ℕ := 2^(w-1)
    5 < 2^w → M < 2^w → 2*(M*M) < 2^w → G+1 < 2^w → 2*D ≤ 2^w →
    m*G < 2^w → B < 2^w → P < bias → P+bias < 2^w → 2*((2*d)*(P*P)) < 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ 7+m*(L*2*d*d*(2*2^h)+9*d^3*L+26*d*d)+2*d*d*(m+2) +
        (9*d^3*v + d*(4*d) + (2*d+3)*d) + 2*d ∧
      ∀ y : Qubits N,
        let u : ℕ → ℤ := fun i => if hi : i < N then if y ⟨i,hi⟩ then -1 else 0 else 0
        let W (t : Fin m) :=
          (List.ofFn (fun j : Fin L => num (fun i => y (loc t j i)))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one d)
        let k (t : Fin m) := bitsEquivFin b (fun i => y (bits t i))
        let Round (a : ℤ) := if a < 0 then -((S:ℤ)*(-a)/(D:ℤ)) else (S:ℤ)*a/(D:ℤ)
        let Gm (t : Fin m) : Section5IntegerMatrix d :=
          ⟨fun i j => Round ((W t).re i (k t)*(W t).re j (k t)+(W t).im i (k t)*(W t).im j (k t)),
           fun i j => Round ((W t).im i (k t)*(W t).re j (k t)-(W t).re i (k t)*(W t).im j (k t))⟩
        let T : Section5IntegerMatrix d :=
          ⟨fun i j => ((d:ℤ)+1)*(∑ t, (Gm t).re i j) + (if i=j then -(O:ℤ) else 0),
           fun i j => ((d:ℤ)+1)*(∑ t, (Gm t).im i j)⟩
        let Y := T.power v
        safe w u code ∧
          ∃ j : Fin d, (∀ k, Y.columnScore k ≤ Y.columnScore j) ∧ ∀ i,
            (-(bias:ℤ) ≤ Y.re i j ∧ run u code (ore i) = Y.re i j+(bias:ℤ)) ∧
            (-(bias:ℤ) ≤ Y.im i j ∧ run u code (oim i) = Y.im i j+(bias:ℤ)) := by sorry
