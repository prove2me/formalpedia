-- Prove2me | Theorems.hex_4a.hex_62.Thm_SparseRatInterp_lemma_2_16_recover
-- name    : SparseRatInterp.lemma_2_16_recover
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T02:08:10.298104+00:00
-- url     : https://prove2.me/theorems/4a626ac1-d8ba-43a0-8e56-b29d537d8eb5
-- title:
--   Lemma 2.16 (1), second part — $f\in\mathcal P(n,s,d)$ is recovered from $f(G_{(m)})$ in time $\mathrm{poly}(m)$
-- statement:
--   Let $f\in\mathcal P(n,s,d)$ and $m=(nds)^2$. Then $f$ can be recovered from $f(G_{(m)})$, given as a polynomial in the six generator variables $(t,y,z,w,u,v)$, in deterministic time $\mathrm{poly}(m)$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the generator is `genE e n m` (least prime $q\ge m$, all three node families the first elements of the machine's enumeration). The input is $n,s,d$ and the list of terms of $f(G_{(m)})$; the output $f$ is stored at the address in word cell $0$. The step bound is $C(m+n+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 2.16 (1), p. 10 ([CS26b, Lemma 3.4])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_2_16_recover :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d : ℕ),
      (Infinite K ∨ C * (ksM n s d + n + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (ksM n s d + n + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ f : MvPolynomial (Fin n) K, InP s d f →
      ∀ terms : List (K × (Fin 6 → ℕ)),
        IsSparseRep (bind₁ (genE e n (ksM n s d)) f) terms →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fun _ _ => none) T
          (loadWords w (sparseWords [(n : ℤ), (s : ℤ), (d : ℤ)] terms))
          (loadFields (sparseFields terms : List K)) = some res ∧
        T ≤ C * (ksM n s d + n + 2) ^ C ∧
        res.facCalls = 0 ∧
        decodePoly n res.wm res.fm (outPtr res.wm) = f := by sorry

end SparseRatInterp
