-- Prove2me | Theorems.hex_ca.hex_e8.Thm_SparseRatInterp_theorem_2_14
-- name    : SparseRatInterp.theorem_2_14
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T02:06:44.73884+00:00
-- url     : https://prove2.me/theorems/cae86c3c-5033-42fa-9cb2-c3ea3d6d34f5
-- title:
--   Theorem 2.14 (Klivans–Spielman) — $f\in\mathcal P(n,s,d)$ is recovered from $f(G^{KS}_{(m)})$, $m=(nds)^2$, in time $\mathrm{poly}(m)$
-- statement:
--   Let $f\in\mathcal P(n,s,d)$ and $m=(nds)^2$. Then $f$ can be recovered, in deterministic time $\mathrm{poly}(m)$, from $f\bigl(G^{KS}_{(m)}(t,y,z,w)\bigr)$ given as a polynomial in the four variables $(t,y,z,w)$. In particular $f\mapsto f(G^{KS}_{(m)})$ is injective on $\mathcal P(n,s,d)$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the generator is `ksGenE e n m` (least prime $q\ge m$, nodes the first elements of the machine's enumeration $e$). The input is $n,s,d$ and the list of terms of the four-variate polynomial $f(G^{KS}_{(m)})$; the output polynomial $f$ is stored at the address in word cell $0$. The step bound is $C(m+n+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Theorem 2.14, p. 10 ([KS01], [CS26b, §3])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem theorem_2_14 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d : ℕ),
      (Infinite K ∨ C * (ksM n s d + n + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (ksM n s d + n + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ f : MvPolynomial (Fin n) K, InP s d f →
      ∀ terms : List (K × (Fin 4 → ℕ)),
        IsSparseRep (bind₁ (ksGenE e n (ksM n s d)) f) terms →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fun _ _ => none) T
          (loadWords w (sparseWords [(n : ℤ), (s : ℤ), (d : ℤ)] terms))
          (loadFields (sparseFields terms : List K)) = some res ∧
        T ≤ C * (ksM n s d + n + 2) ^ C ∧
        res.facCalls = 0 ∧
        decodePoly n res.wm res.fm (outPtr res.wm) = f := by sorry

end SparseRatInterp
