-- Prove2me | Theorems.hex_c9.hex_22.Thm_FoundationsML_MultiClass_structured_m3n_svmstruct_representer
-- name    : FoundationsML.MultiClass.structured_m3n_svmstruct_representer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:02:45.295088+00:00
-- url     : https://prove2.me/theorems/c9226dd9-299c-4a1b-a2f8-8237b085fdbc
-- title:
--   Representer property for M3N (9.22) and SVMStruct (9.23)
-- statement:
--   This is the representer property behind the claim that M3N and SVMStruct "admit a natural use of PDS kernels" (Section 9.5).
--
--   Let $F$ be a real inner-product space and $\Phi:\mathcal X\times\mathcal Y\to F$ a joint feature map, with $\mathcal Y$ finite and $|\mathcal Y|\ge2$. Let $L:\mathcal Y\times\mathcal Y\to\mathbb R$ be a loss, $C\in\mathbb R$, and $(x_1,y_1),\dots,(x_m,y_m)$ a sample. Write
--   $$
--   d_{iy}=\Phi(x_i,y_i)-\Phi(x_i,y)
--   $$
--   for the difference feature vectors. For every $w\in F$ there are coefficients $\alpha_{iy}\in\mathbb R$ such that $w'=\sum_{i,y}\alpha_{iy}\,d_{iy}$ satisfies:
--
--   1. (kernel expansion) for all $j,z$,
--   $$
--   \langle w',d_{jz}\rangle=\sum_{i,y}\alpha_{iy}\langle d_{iy},d_{jz}\rangle ,
--   $$
--   so all inner products of $w'$ with the data are computed from the kernel $K((x,y),(x',y'))=\langle\Phi(x,y),\Phi(x',y')\rangle$;
--   2. $\langle w',d_{jz}\rangle=\langle w,d_{jz}\rangle$ for all $j,z$;
--   3. $\|w'\|\le\|w\|$;
--   4. the M3N objective (9.22) at $w'$ is at most its value at $w$:
--   $$
--   \tfrac12\|w'\|^2+C\sum_i\max_{y\ne y_i}\max\bigl(0,L(y_i,y)-\langle w',d_{iy}\rangle\bigr)\le\tfrac12\|w\|^2+C\sum_i\max_{y\ne y_i}\max\bigl(0,L(y_i,y)-\langle w,d_{iy}\rangle\bigr);
--   $$
--   5. likewise, the SVMStruct objective (9.23) at $w'$ is at most its value at $w$.
--
--   Consequently both problems may be solved over $w=\sum_{i,y}\alpha_{iy}d_{iy}$. Their solutions and predictions $\arg\max_y\langle w,\Phi(x,y)\rangle$ then depend on the data only through kernel values, which allows PDS kernels and non-linear models.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.5, p. 235: M3N (9.22) "admits a natural use of PDS kernels" and SVMStruct (9.23) "naturally admits the use of PDS kernels"; cf. the representer theorem, Theorem 6.11

import Mathlib

namespace FoundationsML.MultiClass

theorem structured_m3n_svmstruct_representer {X Y F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m : ℕ}
    (Φ : X → Y → F) (L : Y → Y → ℝ) (C : ℝ) (x : Fin m → X) (y : Fin m → Y) (w : F) :
    ∃ α : Fin m → Y → ℝ,
      (∀ j z, inner ℝ (∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y'))
          (Φ (x j) (y j) - Φ (x j) z) =
        ∑ i, ∑ y', α i y' * inner ℝ (Φ (x i) (y i) - Φ (x i) y') (Φ (x j) (y j) - Φ (x j) z)) ∧
      (∀ j z, inner ℝ (∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y'))
          (Φ (x j) (y j) - Φ (x j) z) = inner ℝ w (Φ (x j) (y j) - Φ (x j) z)) ∧
      ‖∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y')‖ ≤ ‖w‖ ∧
      (1 / 2) * ‖∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y')‖ ^ 2 +
          C * ∑ i, (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun y' => max 0 (L (y i) y' - inner ℝ
              (∑ i', ∑ y'', α i' y'' • (Φ (x i') (y i') - Φ (x i') y''))
              (Φ (x i) (y i) - Φ (x i) y'))) ≤
        (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
          Finset.univ_nontrivial.erase_nonempty
            (fun y' => max 0 (L (y i) y' - inner ℝ w (Φ (x i) (y i) - Φ (x i) y'))) ∧
      (1 / 2) * ‖∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y')‖ ^ 2 +
          C * ∑ i, (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun y' => L (y i) y' * max 0 (1 - inner ℝ
              (∑ i', ∑ y'', α i' y'' • (Φ (x i') (y i') - Φ (x i') y''))
              (Φ (x i) (y i) - Φ (x i) y'))) ≤
        (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
          Finset.univ_nontrivial.erase_nonempty
            (fun y' => L (y i) y' * max 0 (1 - inner ℝ w (Φ (x i) (y i) - Φ (x i) y'))) := by sorry

end FoundationsML.MultiClass
