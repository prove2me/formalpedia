-- Prove2me | Theorems.hex_66.hex_ba.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_final_assembly
-- name    : QuantumOnePCA369.PauliPCA.davis_kahan_final_assembly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:09.803379+00:00
-- url     : https://prove2.me/theorems/66ba4218-8299-5bd5-840c-16f62501f998
-- title:
--   End of Lemma 4.1: $I\le\frac{2a}\Delta+\frac{32e^2}{\Delta^2}$ from the root-infidelity bound
-- statement:
--   Let $I\in[0,1]$, $a\ge0$, $\Delta>0$ and $e\ge0$. Suppose that whenever $a<\Delta$,
--
--   $$\sqrt I\le\sqrt{\frac a\Delta}+\frac{2e}{\Delta-a}.$$
--
--   Then
--
--   $$I\le\frac{2a}{\Delta}+\frac{32\,e^2}{\Delta^2}.$$
--
--   This is the final assembly of Lemma 4.1 with explicit constants. Here $I=1-|\langle\hat\psi|\psi\rangle|^2$ is the infidelity, $a=\lambda\|(I-\Pi)\psi\|^2$, and $e=\|\xi\|_\infty$. The hypothesis combines the root-infidelity triangle inequality with the bound $\sqrt{1-|\langle\phi|\psi\rangle|^2}\le\sqrt{a/\Delta}$ and the Davis–Kahan bound $\sqrt{1-|\langle\hat\psi|\phi\rangle|^2}\le2e/(\Delta-a)$. The case $\Delta\le2a$ is immediate because then $2a/\Delta\ge1\ge I$; otherwise $\Delta-a>\Delta/2$, and squaring gives the claim. The conclusion is the statement of Lemma 4.1, $1-|\langle\hat\psi|\psi\rangle|^2\lesssim\frac\lambda\Delta\|(I-\Pi)\psi\|^2+\frac{\|\xi\|^2_\infty}{\Delta^2}$, with constants $2$ and $32$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), end of the proof of Lemma 4.1 (p. 13): "By Davis-Kahan, $1-|\langle\hat\psi|\phi\rangle|^2\lesssim\Big(\frac{\|\xi\|_\infty}{\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2}\Big)^2\lesssim\frac{\|\xi\|^2_\infty}{\Delta^2}$. In the second inequality, we used the fact that if $\Delta<2\lambda\|(I-\Pi)|\psi\rangle\|_2^2$, the global claim is immediate. Conclude by a triangle inequality on root infidelity then squaring."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem davis_kahan_final_assembly :
    ∀ (I a Δ e : ℝ), 0 ≤ I → I ≤ 1 → 0 ≤ a → 0 < Δ → 0 ≤ e → (a < Δ → Real.sqrt I ≤ Real.sqrt (a / Δ) + 2 * e / (Δ - a)) → I ≤ 2 * a / Δ + 32 * e ^ 2 / Δ ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
