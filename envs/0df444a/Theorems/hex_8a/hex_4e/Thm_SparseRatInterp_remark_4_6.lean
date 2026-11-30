-- Prove2me | Theorems.hex_8a.hex_4e.Thm_SparseRatInterp_remark_4_6
-- name    : SparseRatInterp.remark_4_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T05:30:54.541938+00:00
-- url     : https://prove2.me/theorems/8a4ea16c-61d9-4adc-afe0-02ef0d2d3e21
-- title:
--   Remark 4.6 — the algorithm of Theorem 1.6 queries the fractions only on the images of $R_1,\dots,R_n$ and $\Gamma$
-- statement:
--   The arbitrary-characteristic proof of Theorem 1.6 only requires blackbox access to the fractions $a_j/b$ on the images of $R_1,\dots,R_n$ and $\Gamma$: Lemma 4.4 uses the fractions only after composition with the maps $R_i$, and Lemma 4.5 only after composition with $\Gamma$.
--
--   Precisely: there is an algorithm with the guarantees of Theorem 1.6 (recovering $\lambda b,\lambda a_1,\dots,\lambda a_N$ in $\mathrm{poly}(n,N,d,s^d)$ operations) all of whose blackbox queries are made at points of the form $\Gamma(\xi)$, $\xi\in K^4$, or $R_i(\xi,u)$, $\xi\in K^8$, $u\in K$, $1\le i\le n$.
--
--   **Formalization Note** As in Theorem 1.6, with the list of queries of the run (`res.queries`) constrained: the first $n$ coordinates of every query point equal those of $\Gamma(\xi)$ (`ksGenE`) or of $R_i(\xi,u)$ (`hybRE`) with $m$ as in (4).
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Remark 4.6, p. 15

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem remark_4_6 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n s d N : ℕ),
      (Infinite K ∨ C * (n + N + d + s ^ d + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + N + d + s ^ d + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (a : Fin N → MvPolynomial (Fin n) F) (b : MvPolynomial (Fin n) F),
        b ≠ 0 → InP s d b → (∀ j, InP s d (a j)) → JointCoprime b a →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e
          (fracBox (fun j => map (algebraMap F K) (a j)) (map (algebraMap F K) b)) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (N : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + N + d + s ^ d + 2) ^ C ∧
        res.facCalls = 0 ∧
        (∃ lam : F, lam ≠ 0 ∧
          decodePolys n res.wm res.fm (outPtr res.wm) =
            map (algebraMap F K) (MvPolynomial.C lam * b) ::
              List.ofFn fun j => map (algebraMap F K) (MvPolynomial.C lam * a j)) ∧
        ∀ qp ∈ res.queries,
          (∃ ξ : Fin 4 → K, ∀ k : Fin n,
              qp.2 k = MvPolynomial.eval ξ (ksGenE e n (paramM n s d) k)) ∨
          (∃ (i : Fin n) (ξ : Fin 8 → K) (u : K), ∀ k : Fin n,
              qp.2 k = Polynomial.eval u
                ((hybRE e n (paramM n s d) i k).map (MvPolynomial.eval ξ))) := by sorry

end SparseRatInterp
