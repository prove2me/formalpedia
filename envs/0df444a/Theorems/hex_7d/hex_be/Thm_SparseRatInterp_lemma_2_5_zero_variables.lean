-- Prove2me | Theorems.hex_7d.hex_be.Thm_SparseRatInterp_lemma_2_5_zero_variables
-- name    : SparseRatInterp.lemma_2_5_zero_variables
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T16:19:51.553153+00:00
-- url     : https://prove2.me/theorems/7dbe0dff-ce19-5ec5-9bae-b52af67db5a2
-- title:
--   Zero-variable rational interpolation in eleven RAM instructions
-- statement:
--   There is one program for the algebraic RAM with blackbox queries that recovers a reduced fraction in zero variables after at most eleven instructions. For every field, every input degree parameter d, and every width of at least four bits, it makes exactly one blackbox query and no factorization calls. Its decoded output is a pair of constant polynomials p,q with q nonzero, pg=fq and p,q relatively prime. The program does not read the encoded d word; d can exceed the word range.
-- source:
--   Aminadav Chuyoon and Amir Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 #569, Lemma 2.5, §2, p. 8. https://eccc.weizmann.ac.il/report/2026/108/. Zero-variable implementation for the Prove2Me algebraic RAM and polynomial decoder.

import Mathlib
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_2_5_zero_variables :
    ∃ P : List BInstr,
      ∀ (K : Type) [Field K] (d w : ℕ), 4 ≤ w →
        ∀ (fac : FactorOracle K) (e : ℕ → K) (f g : MvPolynomial (Fin 0) K), g ≠ 0 →
        ∃ res : BResult K w,
          brun P fac e (fracBox (fun _ : Fin 1 => f) g) 11
            (loadWords w [0,(d : ℤ)]) (loadFields ([] : List K)) = some res ∧
          res.facCalls = 0 ∧ res.queries.length = 1 ∧
          ∃ p q : MvPolynomial (Fin 0) K,
            decodePolys 0 res.wm res.fm (outPtr res.wm) = [p,q] ∧
            q ≠ 0 ∧ p*g = f*q ∧ IsRelPrime p q := by sorry

end SparseRatInterp
