-- Prove2me | Theorems.hex_73.hex_11.Thm_ScroogeSRQC_Main_claim_2
-- name    : ScroogeSRQC.Main.claim_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:55.454633+00:00
-- url     : https://prove2.me/theorems/73111baa-9c61-52aa-b284-a2c8c72ad12c
-- title:
--   Claim 2 (proof of Theorem 3) — $|H(\Phi)|=|H(\phi)|$
-- statement:
--   **Claim 2.** Let $A=A_1A_2$ and $B=B_1B_2$ with $|A_1|=k_A$, $|A_2|=n_A-k_A$, $|B_1|=k_B$, $|B_2|=n_B-k_B$; let $U$ and $V$ be Clifford unitaries on $A$ and $B$, let $|\phi\rangle$ be a stabilizer state on $A_2B_2$ and $|\Phi\rangle=|0^{k_A}\rangle_{A_1}|0^{k_B}\rangle_{B_1}|\phi\rangle_{A_2B_2}$. With $R=\pm(U^\dagger\otimes V^\dagger)\{I,Z\}^{\otimes n}(U\otimes V)$ (C32), $T=\{P:Z(w)\otimes P\in R\text{ for some }w\}$ (C34),
--   $$H(\Phi)=S_R(\Phi)/(S^R_A(\Phi)S^R_B(\Phi)),\qquad H(\phi)=S_T(\phi)/(S^T_{A_2}(\phi)S^T_{B_2}(\phi)),$$
--   we have
--   $$|H(\Phi)|=|H(\phi)|.$$
--
--   The claim transfers the count of non-local stabilizers of a $\mathcal D_\rho$ sample to that of a uniformly random stabilizer state, completing Theorem 3.
--
--   Differences from the source:
--   - generalization: U, V the Clifford unitaries of Lemma 2 applied to ρ_A ⊗ ρ_B and φ a sample of the uniform stabilizer distribution (proof of Theorem 3) → arbitrary Clifford unitaries U, V and an arbitrary stabilizer state φ on A2 B2; reason: the claim's proof uses only these properties; the case of the proof of Theorem 3 is an instance
--   - encoding: orders of the quotient groups H(Φ), H(φ) → |G|/|N| as rational numbers, with N the set of products S^R_A S^R_B (resp. S^T_{A2} S^T_{B2}); reason: Lagrange's theorem; same values
--   - encoding: qubit order A1 A2 | B1 B2 → the register (Fin k_A ⊕ Fin l_A) ⊕ (Fin k_B ⊕ Fin l_B); reason: relabelling of qubits
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 1, PDF p. 38, Claim 2 (with Eqs. (C32)–(C34) and the definitions of H(Φ), H(φ) on the same page)

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_17.hex_42.Def_ScroogeSRQC_Main_StabProduct

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- **Claim 2** (arXiv:2608.12255v1, proof of Theorem 3, PDF p. 38). Let `U` and `V` be Clifford
unitaries on `A = A1 A2` and `B = B1 B2` (`|A1| = k_A`, `|A2| = l_A`, `|B1| = k_B`,
`|B2| = l_B`), let `|φ⟩` be a stabilizer state on `A2 B2` and `|Φ⟩ = |0^{k_A}⟩|0^{k_B}⟩|φ⟩`.
With `R = ±(U† ⊗ V†){I,Z}^{⊗n}(U ⊗ V)` (C32), `T` as in (C34),
`H(Φ) = S_R(Φ)/(S^R_A(Φ) S^R_B(Φ))` and `H(φ) = S_T(φ)/(S^T_{A2}(φ) S^T_{B2}(φ))`,
`|H(Φ)| = |H(φ)|`. -/
theorem claim_2 (kA lA kB lB : ℕ)
    (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
    (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ)
    (hU : IsClifford U) (hV : IsClifford V)
    (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) (hφ : IsStabState φ) :
    orderHPhi U V φ = orderHphi U V φ := by sorry

end ScroogeSRQC.Main
