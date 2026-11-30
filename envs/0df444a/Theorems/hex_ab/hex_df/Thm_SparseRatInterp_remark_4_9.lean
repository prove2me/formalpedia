-- Prove2me | Theorems.hex_ab.hex_df.Thm_SparseRatInterp_remark_4_9
-- name    : SparseRatInterp.remark_4_9
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:55.08913+00:00
-- url     : https://prove2.me/theorems/abdf3c6d-906b-5fc5-a44b-55fbb408516d
-- title:
--   Remark 4.9 — in characteristic zero, rational interpolation with queries only on the image of $G_{(m)}$
-- statement:
--   The characteristic-zero proof of Theorem 1.6 only requires blackbox access to the fractions on the image of $G_{(m)}$: the maps $\widehat R_i$ are the revived generators of (3), and $\Gamma$ is obtained by setting $u=0$ in $G_{(m)}$.
--
--   Precisely: over a field $K$ of characteristic zero there is an algorithm with the guarantees of Theorem 1.6 (recovering $\lambda b,\lambda a_1,\dots,\lambda a_N$ in $\mathrm{poly}(n,N,d,s^d)$ operations) all of whose blackbox queries are made at points $G_{(m)}(\xi)$, $\xi\in K^6$, with $m$ as in (4).
--
--   **Formalization Note** Stated over one field $K$ of characteristic zero (which is infinite), with $\lambda\in K\setminus\{0\}$; the first $n$ coordinates of every query point of the run equal those of `genE e n m` evaluated at some $\xi\in K^6$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Remark 4.9, p. 16 (and §4.1.3)

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem remark_4_9 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] [CharZero K] (n s d N : ℕ),
      ∀ w : ℕ, C * Nat.log 2 (n + N + d + s ^ d + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (a : Fin N → MvPolynomial (Fin n) K) (b : MvPolynomial (Fin n) K),
        b ≠ 0 → InP s d b → (∀ j, InP s d (a j)) → JointCoprime b a →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fracBox a b) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (N : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + N + d + s ^ d + 2) ^ C ∧
        res.facCalls = 0 ∧
        (∃ lam : K, lam ≠ 0 ∧
          decodePolys n res.wm res.fm (outPtr res.wm) =
            (MvPolynomial.C lam * b) :: List.ofFn fun j => MvPolynomial.C lam * a j) ∧
        ∀ qp ∈ res.queries, ∃ ξ : Fin 6 → K, ∀ k : Fin n,
          qp.2 k = MvPolynomial.eval ξ (genE e n (paramM n s d) k) := by sorry

end SparseRatInterp
