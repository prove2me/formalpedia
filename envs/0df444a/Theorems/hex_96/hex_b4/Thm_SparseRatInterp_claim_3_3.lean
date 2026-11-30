-- Prove2me | Theorems.hex_96.hex_b4.Thm_SparseRatInterp_claim_3_3
-- name    : SparseRatInterp.claim_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:09:19.603413+00:00
-- url     : https://prove2.me/theorems/96b4efc0-085c-55cf-ab28-f2d07748f502
-- title:
--   Claim 3.3 — a $k\times k$ minor of a matrix with $s$-sparse columns has $\le s^k$ monomials and individual degree $\le kd$; a sparse rank certificate
-- statement:
--   Let $F$ be an arbitrary field and $M\in F[x]^{a\times b}$. Suppose that each column of $M$ can be written as
--
--   $$
--   \sum_{\mu\in A_j}v_{j,\mu}\,x^{\mu},\qquad|A_j|\le s,\quad v_{j,\mu}\in F^a,
--   $$
--
--   where every monomial $x^\mu$ has individual degree at most $d$. Then every $k\times k$ minor of $M$ has at most $s^k$ monomials and individual degree at most $kd$.
--
--   Moreover, if $M$ has rank $r\ge1$ over $F(x)$, then there is a non-zero polynomial $\Phi$ with at most $s^r$ monomials and individual degree at most $rd$ such that every $F$-algebra homomorphism $\sigma:F[x]\to K$ into a field with $\sigma(\Phi)\ne0$ preserves the rank of $M$.
--
--   **Formalization Note** The column hypothesis says that the supports of all entries of column $j$ lie in one set $A_j$ of at most $s$ exponent vectors with entries at most $d$. A $k\times k$ minor is the determinant of `M.submatrix ρ κ` for arbitrary row and column selections.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Claim 3.3, p. 11

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem claim_3_3 {F : Type} [Field F] (n a b s d : ℕ)
    (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) F))
    (hcol : ∀ j : Fin b, ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧ (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧
      ∀ r : Fin a, (M r j).support ⊆ A) :
    (∀ (k : ℕ) (ρ : Fin k → Fin a) (κ : Fin k → Fin b),
      IsSparse (s ^ k) (M.submatrix ρ κ).det ∧ IndDegLE (k * d) (M.submatrix ρ κ).det) ∧
    ∀ r : ℕ, 1 ≤ r →
      (M.map (algebraMap (MvPolynomial (Fin n) F)
        (FractionRing (MvPolynomial (Fin n) F)))).rank = r →
      ∃ Φ : MvPolynomial (Fin n) F, Φ ≠ 0 ∧ IsSparse (s ^ r) Φ ∧ IndDegLE (r * d) Φ ∧
        ∀ (L : Type) [Field L] [Algebra F L] (σ : MvPolynomial (Fin n) F →ₐ[F] L),
          σ Φ ≠ 0 → (M.map σ).rank = r := by sorry

end SparseRatInterp
