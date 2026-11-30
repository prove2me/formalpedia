-- Prove2me | Theorems.hex_bd.hex_63.Thm_QuantumOnePCA369_PauliPCA_quantum_one_pca_rescaled
-- name    : QuantumOnePCA369.PauliPCA.quantum_one_pca_rescaled
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:50:54.342364+00:00
-- url     : https://prove2.me/theorems/bd63c2e5-ccff-55cd-9d86-0d6ad3fce4da
-- title:
--   Theorem 1.1 with Algorithm 4 run at accuracy $\varepsilon/C_0$
-- statement:
--   Theorem 1.1 of the paper holds for Algorithm 4 when its accuracy parameter is rescaled by an absolute constant.
--
--   Let $\rho$ be an $n$-qubit density matrix ($n\ge1$) with top eigenvalue $\lambda$, second eigenvalue $\lambda_2<\lambda$, spectral gap $\Delta=\lambda-\lambda_2$ and unit top eigenvector $|\psi\rangle$. For $\varepsilon,\delta>0$ put $\eta=\max(1-\lambda,\varepsilon)$ and
--
--   $$L=n+\log(2+1/\varepsilon)+\log(2+1/\Delta)+\log(2+\eta),\qquad D=\log(2+1/\delta).$$
--
--   There are absolute constants $C_M$, $C_0\ge1$, $C$ and $a$ such that Algorithm 4 with constant $C_M$, run on inputs $\Delta$, $\eta_0=\max(1-\lambda,\varepsilon/C_0)$, accuracy $\varepsilon/C_0$ and confidence $\delta$, has the following properties.
--
--   1. It uses at most $\Big\lceil C\,\dfrac{2^n\eta^2}{\Delta^3\varepsilon^3}\,L^a D\Big\rceil$ copies of $\rho$.
--   2. On every run its running time is at most $C\Big\lceil\dfrac{2^n}{\varepsilon}\Big(\dfrac{\eta}{\Delta\varepsilon}\Big)^aL^aD\Big\rceil$, and it outputs a unit vector $|\hat\psi\rangle$.
--   3. With probability at least $1-\delta$,
--
--   $$|\langle\hat\psi|\psi\rangle|^2\ \ge\ 1-\varepsilon .$$
--
--   So the copy and time bounds of Theorem 1.1, stated in terms of the user's $\varepsilon$ and $\eta$, hold together with the exact fidelity guarantee $1-\varepsilon$. The only difference from the literal statement is the internal accuracy parameter $\varepsilon/C_0$ that Algorithm 4 receives. The paper's analysis only gives fidelity $1-O(\varepsilon)$ for accuracy parameter $\varepsilon$ (its estimates carry absolute constants), so the $\tilde O$-statement of Theorem 1.1 is recovered in this form.
--
--   **Formalization Note** `alg4 ch CM n Δ η ε δ` is the platform's run of Algorithm 4 (definition `Alg4Run`), and `polylogL`, `confD` are the platform's $L$ and $D$. Exponents are real (`rpow`), and the input $\eta_0$ is $\max(1-\lambda,\varepsilon/C_0)$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Theorem 1.1 (p. 2) and Theorem 4.1 (Algorithm 4, p. 13): "given $\Delta,\eta,\varepsilon>0$, and $N$ copies of $\rho$, where $N=\tilde O\big(\frac{2^n\eta^2}{\Delta^3\varepsilon^3}\log(1/\delta)\big)$, produces a pure state $|\hat\psi\rangle$ such that $|\langle\hat\psi|\psi\rangle|^2\ge1-\varepsilon$ with probability at least $1-\delta$." This theorem is Theorem 1.1 with Algorithm 4 run at accuracy parameter $\varepsilon/C_0$ (an absolute constant rescaling).

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem quantum_one_pca_rescaled :
    ∃ CM C₀ C a : ℝ, 1 ≤ C₀ ∧ ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (hρ : IsDensity ρ) (ψ : Bits n → ℂ) (ε δ : ℝ),
      let lam := sortedEig hρ.1.isHermitian 0
      let lam₂ := sortedEig hρ.1.isHermitian 1
      let Δ := lam - lam₂
      let η := max (1 - lam) ε
      let P := alg4 ch CM n Δ (max (1 - lam) (ε / C₀)) (ε / C₀) δ
      1 ≤ n → lam₂ < lam → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 0 < ε → 0 < δ →
      P.copies ≤ ⌈C * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
        (∀ (r : P.Rand) (y : P.Copy → Bits n),
          (P.runTime r y : ℝ) ≤
              C * ⌈(2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ a * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
            normSq2 (P.output r y).toVec = 1) ∧
        1 - δ ≤ P.prob ρ (fun r y => 1 - ε ≤ Complex.normSq (braket (P.output r y).toVec ψ)) := by sorry

end QuantumOnePCA369.PauliPCA
