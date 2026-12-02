-- Prove2me | Theorems.hex_cf.hex_b8.Thm_GL2QFT_Circuits_shorDlog_jointGcd_tail
-- name    : GL2QFT.Circuits.shorDlog_jointGcd_tail
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T16:09:23.773539+00:00
-- url     : https://prove2.me/theorems/cfb8d81b-7555-59ed-af9b-9ecaa5b055ad
-- title:
--   Uniform failure bound for gcd recovery from random residues
-- statement:
--   Let $N\geq1$ and $m\geq0$. Draw $m+2$ independent uniform residues modulo $N$, and write $U_i$ for their least nonnegative integer representatives. Then
--
--   $$
--   \Pr[\gcd(N,U_1,\ldots,U_{m+2})\ne1]\leq 2^{-m}.
--   $$
--
--   The estimate is independent of the order $N$. It bounds the number of Fourier samples needed for the Bézout recovery step in a cyclic discrete-logarithm algorithm.
-- source:
--   Finite-sample estimate derived for the amplification in the proof of toolbox Lemma 6.8. Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, §6.4.1, proof of Lemma 6.8, https://arxiv.org/abs/2608.28573. The underlying repeated-sample Bézout recovery is Algorithm 3, step 7, in Childs and van Dam, Quantum algorithms for algebraic problems, §IV.B.2, Algorithm 3, steps 3–7 and equations (37)–(41), https://arxiv.org/pdf/0812.0380#page=10.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

theorem GL2QFT.Circuits.shorDlog_jointGcd_tail (N m : ℕ) [NeZero N] :
    ((Finset.univ.filter fun u : Fin (m + 2) → ZMod N =>
      (List.ofFn fun i => (u i).val).foldl Nat.gcd N ≠ 1).card : ℝ) / (N : ℝ) ^ (m + 2)
      ≤ (1 / 2 : ℝ) ^ m := by sorry
