-- Prove2me | Theorems.hex_ce.hex_65.Thm_GaussFlowTest_lemma_E_2
-- name    : GaussFlowTest.lemma_E_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:31:06.317164+00:00
-- url     : https://prove2.me/theorems/ce6547c4-ae55-5b00-8cbb-44e9f127c82b
-- title:
--   Lemma E.2 — $\|\Lambda\psi^{\otimes2}\|^2=2n-\|\Gamma(\psi)\|_F^2$; $R_{GF,2}(\psi)=0$ iff $\psi\in G_F$ (iff $\psi\in G_F^\sigma$ in parity sector $\sigma$)
-- statement:
--   For every $n$ and every unit $\psi$ of the $n$-mode fermionic Fock space $\mathbb C^{2^n}$: $\|\Lambda\psi^{\otimes2}\|^2=2n-\|\Gamma(\psi)\|_F^2$ (E.5), with $\Lambda=\sum_{\mu=1}^{2n}\gamma_\mu\otimes\gamma_\mu$ (E.1) and $\Gamma_{\mu\nu}(\psi)=\frac i2\langle\psi,[\gamma_\mu,\gamma_\nu]\psi\rangle$ (E.3). Consequently $R_{GF,2}(\psi)=0$ iff $\psi\in G_F$ (no parity promise), and for $\psi$ of parity $\sigma$, $R_{GF,2}(\psi)=0$ iff $\psi\in G_F^\sigma$.
--
--   Differences from the source:
--   - encoding: Fock space, Majoranas, $G_F$, $P_{GF,2}$ → Jordan–Wigner $\ell^2(\mathrm{Fin}\,n\to\mathrm{Fin}\,2)$, published `FermiCap.Gaussian.majorana` (0-based), `GaussTesting.Gf`, `GaussTesting.testGf` ($\ker\Lambda$, $\Lambda=2\sum_j(c_j\otimes c_j^\dagger+c_j^\dagger\otimes c_j)=\sum_\mu\gamma_\mu\otimes\gamma_\mu$); reason: same objects; modes 0-based
-- source:
--   arXiv:2609.40270v1, Lemma E.2, p. 46

import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Lemma E.2** (exact Gaussianity criterion), arXiv:2609.40270v1, p. 46.
For every unit `ψ` of `n`-mode fermionic Fock space, `‖Λ ψ^{⊗2}‖² = 2n − ‖Γ(ψ)‖_F²` (E.5); hence
`R_{GF,2}(ψ) = 0` iff `ψ ∈ G_F`, and for `ψ` of parity `σ`, `R_{GF,2}(ψ) = 0` iff `ψ ∈ G_F^σ`. -/
theorem lemma_E_2 (n : ℕ) (ψ : Ell2 (Qubits n)) (hψ : ‖ψ‖ = 1) :
    ∑ x, ‖(lambdaOp n).mulVec (fun y => tpow 2 ψ y) x‖ ^ 2 = 2 * (n : ℝ) - frobSq (covMat n ψ) ∧
    (rejProb (testGf n) ψ = 0 ↔ ψ ∈ Gf n) ∧
    ∀ σ : Fin 2, ψ ∈ paritySector n σ → (rejProb (testGf n) ψ = 0 ↔ ψ ∈ GFsig n σ) := by sorry

end GaussFlowTest
