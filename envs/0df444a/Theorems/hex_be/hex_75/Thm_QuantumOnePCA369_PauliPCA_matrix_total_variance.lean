-- Prove2me | Theorems.hex_be.hex_75.Thm_QuantumOnePCA369_PauliPCA_matrix_total_variance
-- name    : QuantumOnePCA369.PauliPCA.matrix_total_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:10.503849+00:00
-- url     : https://prove2.me/theorems/be75c045-3f4f-573c-95c3-a8d7bc3c0589
-- title:
--   Law of total variance for matrices (proof of Lemma 3.6)
-- statement:
--   This is the law of total variance for matrix-valued random variables on a finite two-stage probability space.
--
--   Let $\alpha$ and $\beta$ be finite sets. The first stage $a\in\alpha$ is drawn with probabilities $w_a$ ($\sum_a w_a=1$), and given $a$ the second stage $b\in\beta$ is drawn with conditional probabilities $\kappa_a(b)$ ($\sum_b\kappa_a(b)=1$). Let $Y_{a,b}$ be $d\times d$ complex matrices, and write
--
--   $$c_a=\mathbb E[Y\mid a]=\sum_b\kappa_a(b)\,Y_{a,b},\qquad m=\mathbb EY=\sum_a w_a\,c_a .$$
--
--   Then
--
--   $$\sum_a w_a\sum_b\kappa_a(b)\,(Y_{a,b}-m)^2=\sum_a w_a\sum_b\kappa_a(b)\,(Y_{a,b}-c_a)^2+\sum_a w_a\,(c_a-m)^2 ,$$
--
--   that is, $\mathbb E(Y-\mathbb EY)^2=\mathbb E\,\mathbb E[(Y-\mathbb E[Y\mid a])^2\mid a]+\mathbb E(\mathbb E[Y\mid a]-\mathbb EY)^2$.
--
--   In the proof of Lemma 3.6 the first stage is the random affine map $(A,c)$ of a round and the second stage is the measurement record; the identity splits the second moment of the round estimate $\hat\rho^{(r)}_s$ into a measurement-noise term and a Pauli-sampling term, which are bounded separately.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 10): "Expanding the moment, $\mathbb E[(\hat\rho^{(r)}_s-\mathbb E[\hat\rho^{(r)}_s])^2]=\mathbb E\,\mathbb E[(\hat\rho-\mathbb E[\hat\rho\mid A,c])^2\mid A,c]+\mathbb E[(\mathbb E[\hat\rho\mid A,c]-\mathbb E[\hat\rho])^2]$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem matrix_total_variance :
    ∀ {d : ℕ} {α β : Type} [Fintype α] [Fintype β] (w : α → ℝ), ∑ a, w a = 1 → ∀ (κ : α → β → ℝ), (∀ a, ∑ b, κ a b = 1) → ∀ (Y : α → β → Matrix (Fin d) (Fin d) ℂ), let c : α → Matrix (Fin d) (Fin d) ℂ := fun a => ∑ b, κ a b • Y a b; let m : Matrix (Fin d) (Fin d) ℂ := ∑ a, w a • c a; ∑ a, w a • ∑ b, κ a b • ((Y a b - m) * (Y a b - m)) = ∑ a, w a • ∑ b, κ a b • ((Y a b - c a) * (Y a b - c a)) + ∑ a, w a • ((c a - m) * (c a - m)) := by sorry

end QuantumOnePCA369.PauliPCA
