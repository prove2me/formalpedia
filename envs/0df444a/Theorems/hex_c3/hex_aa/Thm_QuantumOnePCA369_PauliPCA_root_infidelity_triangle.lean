-- Prove2me | Theorems.hex_c3.hex_aa.Thm_QuantumOnePCA369_PauliPCA_root_infidelity_triangle
-- name    : QuantumOnePCA369.PauliPCA.root_infidelity_triangle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:35:27.084072+00:00
-- url     : https://prove2.me/theorems/c3aa9bdc-329d-5ae2-ac8f-221181cbbc2e
-- title:
--   Triangle inequality for root infidelity $\sqrt{1-|\langle a|c\rangle|^2}$ (proof of Lemma 4.1)
-- statement:
--   Let $|a\rangle,|b\rangle,|c\rangle\in\mathbb C^d$ be unit vectors. Then the root infidelity $\sqrt{1-|\langle a|c\rangle|^2}$, the sine of the angle between the corresponding rays, satisfies the triangle inequality
--   $$\sqrt{1-|\langle a|c\rangle|^2}\ \le\ \sqrt{1-|\langle a|b\rangle|^2}+\sqrt{1-|\langle b|c\rangle|^2}.$$
--
--   This is the last step of the proof of Lemma 4.1 (projected Davis–Kahan). There, the infidelity between the estimate $\hat\psi$ and the true top eigenvector $\psi$ is bounded through the intermediate top eigenvector $\phi$ of $\Pi\sigma\Pi$: "Conclude by a triangle inequality on root infidelity then squaring." The same inequality combines the deterministic pruning loss with the statistical error in the proof of Lemma 4.3.
--
--   **Formalization Note** $\langle a|c\rangle$ is `braket a c` and $\|\cdot\|_2^2$ is `normSq2`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 13): "Conclude by a triangle inequality on root infidelity then squaring."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem root_infidelity_triangle :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (a b c : ι → ℂ),
      normSq2 a = 1 → normSq2 b = 1 → normSq2 c = 1 →
      Real.sqrt (1 - Complex.normSq (braket a c)) ≤
        Real.sqrt (1 - Complex.normSq (braket a b)) + Real.sqrt (1 - Complex.normSq (braket b c)) := by sorry

end QuantumOnePCA369.PauliPCA
