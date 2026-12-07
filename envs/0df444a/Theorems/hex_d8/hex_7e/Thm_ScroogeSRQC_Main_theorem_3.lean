-- Prove2me | Theorems.hex_d8.hex_7e.Thm_ScroogeSRQC_Main_theorem_3
-- name    : ScroogeSRQC.Main.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:12.543986+00:00
-- url     : https://prove2.me/theorems/d87e4917-988c-5b72-ac0b-79b95e1ee979
-- title:
--   Theorem 3 — $I(A;B)$ under $\mathcal D_{\rho_A\otimes\rho_B}$ has the law of $I(A;B)$ for a uniformly random stabilizer state
-- statement:
--   **Theorem 3.** Let $\rho=\rho_A\otimes\rho_B$, where $\rho_A$ ($n_A$ qubits) and $\rho_B$ ($n_B$ qubits) are mixed stabilizer states with $2^{k_A}$ and $2^{k_B}$ stabilizers. Let $\mathcal D$ be the uniform distribution over $(n-k_A-k_B)$-qubit stabilizer states, each viewed as a bipartite state between its first $n_A-k_A$ and last $n_B-k_B$ qubits, and let $I(A;B)$ denote the mutual information of the computational-basis output distribution. For every integer $r\ge0$,
--   $$\Pr_{|\psi\rangle\sim\mathcal D_\rho}[I(A;B)=r]=\Pr_{|\phi\rangle\sim\mathcal D}[I(A;B)=r].\tag{C30}$$
--
--   Together with the known law of the number of Z-type stabilizer generators of a random stabilizer state, this explains the conditional-mutual-information statistics observed for deep 2D Clifford circuits (Fig. 2(b)).
--
--   Differences from the source:
--   - encoding: ρ_A on n_A qubits, ρ_B on n_B qubits, D on n − k_A − k_B qubits → registers QA, QB with |QA| = k_A + l_A, |QB| = k_B + l_B, and D on Fin l_A ⊕ Fin l_B; reason: relabelling; avoids natural-number subtraction
--   - encoding: the event I(A;B) = r → equality of the real mutual information (in bits) with the integer r; reason: the event is stated as printed without assuming integrality
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 1, PDF p. 37, Theorem 3, Eq. (C30)

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_17.hex_42.Def_ScroogeSRQC_Main_StabProduct

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- **Theorem 3** (arXiv:2608.12255v1, Appendix C 1, PDF p. 37, Eq. (C30)). Let `ρ = ρ_A ⊗ ρ_B`,
where `ρ_A` (on `n_A = k_A + l_A` qubits) and `ρ_B` (on `n_B = k_B + l_B` qubits) are mixed
stabilizer states with `2^{k_A}` and `2^{k_B}` stabilizers, and let `D` be the uniform
distribution over `(n - k_A - k_B)`-qubit stabilizer states, viewed as bipartite between the
first `n_A - k_A` and the last `n_B - k_B` qubits. For every integer `r ≥ 0`,
`Pr_{|ψ⟩∼D_ρ}[I(A;B) = r] = Pr_{|φ⟩∼D}[I(A;B) = r]`, where `I(A;B)` is the mutual information
of the computational-basis output distribution. -/
theorem theorem_3 {QA QB : Type} [Fintype QA] [DecidableEq QA] [Fintype QB] [DecidableEq QB]
    (ρA : Matrix (QA → Bool) (QA → Bool) ℂ) (ρB : Matrix (QB → Bool) (QB → Bool) ℂ)
    (hA : IsMixedStab ρA) (hB : IsMixedStab ρB) (kA lA kB lB : ℕ)
    (hkA : (stabOf ρA).ncard = 2 ^ kA) (hkB : (stabOf ρB).ncard = 2 ^ kB)
    (hnA : Fintype.card QA = kA + lA) (hnB : Fintype.card QB = kB + lB) (r : ℕ) :
    ensProb (stabScrooge (tensorOp ρA ρB)) (fun P => outputMI P = r) =
      ensProb (unifOn (stabProjSet (Fin lA ⊕ Fin lB))) (fun P => outputMI P = r) := by sorry

end ScroogeSRQC.Main
