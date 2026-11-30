-- Prove2me | Theorems.hex_b6.hex_52.Thm_SparseRatInterp_corollary_5_1_access
-- name    : SparseRatInterp.corollary_5_1_access
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T03:15:02.579918+00:00
-- url     : https://prove2.me/theorems/b652f9e6-8bf8-55fe-8f6f-2ee290ecf1db
-- title:
--   Corollary 5.1, second part — evaluating $f/M$ at a point from blackbox access to $f$, in time $\mathrm{poly}(n,d,s,\ell)$
-- statement:
--   Let $f$ be a product of $\ell$ polynomials in $\mathcal P_{\mathrm{Factors}}(n,s,d)$ and let $M$ be the maximal monomial divisor of $f$. The algorithm of Corollary 5.1 also provides blackbox access to $f/M$: given blackbox access to $f$ and a point $\alpha\in K^n$, the value $(f/M)(\alpha)$ can be computed deterministically in time $\mathrm{poly}(n,d,s,\ell)$ (also when some coordinate of $\alpha$ is $0$).
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the inputs are $n,s,d,\ell$ in the word cells and $\alpha_1,\dots,\alpha_n$ in the field cells $0,\dots,n-1$; the value is stored in the field cell whose address is in word cell $0$. $M$ is the monomial with the published exponent vector `monDivExp f`. The step bound is $C(n+d+s+\ell+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Corollary 5.1, p. 17 ([CS26b, Corollary 3.8])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem corollary_5_1_access :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d ℓ : ℕ),
      (Infinite K ∨ C * (n + d + s + ℓ + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + d + s + ℓ + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ g : Fin ℓ → MvPolynomial (Fin n) K, (∀ r, InPF s d (g r)) →
      ∀ pt : Fin n → K,
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox fun _ : Fin 1 => ∏ r, g r) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (ℓ : ℤ)]) (loadFields (List.ofFn pt)) =
            some res ∧
        T ≤ C * (n + d + s + ℓ + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∃ g' : MvPolynomial (Fin n) K,
          ∏ r, g r =
            monomial (Finsupp.equivFunOnFinite.symm (monDivExp (∏ r, g r))) 1 * g' ∧
          res.fm (outPtr res.wm) = MvPolynomial.eval pt g' := by sorry

end SparseRatInterp
