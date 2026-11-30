-- Prove2me | Theorems.hex_96.hex_ee.Thm_FoundationsML_ModelSelection_erm_empirical_error_zero_beyond_sample_size
-- name    : FoundationsML.ModelSelection.erm_empirical_error_zero_beyond_sample_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:19.461391+00:00
-- url     : https://prove2.me/theorems/96eec96a-9601-41b9-9cac-c3b72d36b20c
-- title:
--   Decreasing ERM empirical errors vanish for $n\ge m+1$
-- statement:
--   Empirical errors that decrease while positive reach zero by index $m+1$ (Section 4.4).
--
--   Let $S_1=(x_1,\dots,x_m)$ be a sample of $m$ points, $c:X\to Y$ a target concept, and $(h_k)_{k\ge1}$ a sequence of hypotheses (in the book, the ERM solutions $h^{ERM}_{S_1,k}$ for nested hypothesis sets $H_k$), with empirical errors $\widehat R_{S_1}(h_k)=\frac1m\big|\{i:h_k(x_i)\ne c(x_i)\}\big|$. Assume that for every $k\ge1$:
--
--   1. if $\widehat R_{S_1}(h_k)>0$, then $\widehat R_{S_1}(h_{k+1})<\widehat R_{S_1}(h_k)$;
--   2. $\widehat R_{S_1}(h_{k+1})\le\widehat R_{S_1}(h_k)$.
--
--   Then
--   $$\widehat R_{S_1}(h_n)=0\qquad\text{for all }n\ge m+1.$$
--
--   This is the observation used to make the cross-validation bound of Theorem 4.4 explicit: since all ERM solutions with index beyond $m+1$ coincide in empirical error, one may assume $k(h^{CV})\le m+1$ and $k(h^{SRM})\le m+1$, which yields $R(f_{CV,S})-R(f_{SRM,S_1})\le2\sqrt{\log(4/\delta)/(2\alpha m)}+2\sqrt{\log(m+1)/(\alpha m)}$.
--
--   **Formalization Note.** The sequence is indexed by $\mathbb N$, and the hypotheses are only used for indices $k\ge1$. For $m=0$ the empirical error is $0$ by the convention $x/0=0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (Cross-validation), p. 70, paragraph 'The learning bound for CV can be made more explicit ... we must then have R_S1(h_ERM_{S1,n}) = 0 for all n >= m+1'

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

namespace FoundationsML.ModelSelection

/-- The remark before the explicit cross-validation bound (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4, p. 70): if the empirical errors
`R̂_{S₁}(h_k)` of the ERM solutions, `k ≥ 1`, are non-increasing and strictly decreasing while
positive, then, since a positive empirical error on `m` points is at least `1/m`, they vanish
for all `n ≥ m + 1`. -/
theorem erm_empirical_error_zero_beyond_sample_size {X Y : Type*} {m : ℕ} (S : Fin m → X) (c : X → Y) (hERM : ℕ → X → Y)
    (hdec : ∀ k, 1 ≤ k → 0 < EmpiricalError S c (hERM k) →
      EmpiricalError S c (hERM (k + 1)) < EmpiricalError S c (hERM k))
    (hmono : ∀ k, 1 ≤ k → EmpiricalError S c (hERM (k + 1)) ≤ EmpiricalError S c (hERM k)) :
    ∀ n, m + 1 ≤ n → EmpiricalError S c (hERM n) = 0 := by sorry

end FoundationsML.ModelSelection
