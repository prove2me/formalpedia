-- Prove2me | Theorems.hex_6e.hex_d3.Thm_ScroogeSRQC_Main_lemma_4
-- name    : ScroogeSRQC.Main.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:31.516554+00:00
-- url     : https://prove2.me/theorems/6ed3d668-0eba-539d-bb1d-f3f37d42c6f5
-- title:
--   Lemma 4 — $\Pr_{\psi\sim\mathcal D_\rho}(S^Z_{\psi_A}=S^Z_{\rho_A})\ge1-2^{-(n_B-k_B)}$
-- statement:
--   **Lemma 4.** Let $[n]=A\sqcup B$, let $\rho_A$ and $\rho_B$ be mixed stabilizer states on $A$ and $B$, where $\rho_B$ has $2^{k_B}$ stabilizers and $n_B=|B|$, and let $\rho=\rho_A\otimes\rho_B$. Write $S^Z_{\rho_A}$ for the Z-type stabilizer subgroup of $\rho$ local on $A$. For $|\psi\rangle\sim\mathcal D_\rho$ let $S^Z_{\psi_A}$ be the Z-type stabilizer subgroup of $|\psi\rangle$ local on $A$. Then
--   $$\Pr_{|\psi\rangle\sim\mathcal D_\rho}\big(S^Z_{\psi_A}=S^Z_{\rho_A}\big)\ge1-\frac1{2^{n_B-k_B}}.\tag{C10}$$
--
--   Applying the stabilizer Scrooge distribution to $\rho_A\otimes\rho_B$ therefore rarely creates new Z-type stabilizers local on $A$, so the marginal output distribution on $A$ is that of $\rho_A$ with high probability.
--
--   Differences from the source:
--   - encoding: [n] = A ⊔ B with A ⊆ [n] → the disjoint union QA ⊕ QB of two registers, with n_B = k_B + l_B; reason: relabelling of qubits; n_B − k_B = l_B avoids natural-number subtraction
--   - encoding: S^Z_{ψ_A}, S^Z_{ρ_A} as groups → the sets of Z-type matrices ±Z(z), z supported on A, with Pψ = ψ (resp. Pρ = ρ), ψ the projector of the sampled state; reason: the groups are equal iff these sets are
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 1, PDF p. 35, Lemma 4, Eq. (C10)

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_17.hex_42.Def_ScroogeSRQC_Main_StabProduct

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- **Lemma 4** (arXiv:2608.12255v1, Appendix C 1, PDF p. 35, Eq. (C10)). Let `ρ = ρ_A ⊗ ρ_B`
be a product of mixed stabilizer states on `[n] = A ⊔ B`, where `ρ_B` has `2^{k_B}` stabilizers
and `n_B = |B| = k_B + l_B`. Then
`Pr_{|ψ⟩∼D_ρ}(S^Z_{ψ_A} = S^Z_{ρ_A}) ≥ 1 - 1/2^{n_B - k_B}`,
where `S^Z_{ψ_A}` (resp. `S^Z_{ρ_A}`) is the group of Z-type stabilizers of `|ψ⟩` (resp. `ρ`)
local on `A`. -/
theorem lemma_4 {QA QB : Type} [Fintype QA] [DecidableEq QA] [Fintype QB] [DecidableEq QB]
    (ρA : Matrix (QA → Bool) (QA → Bool) ℂ) (ρB : Matrix (QB → Bool) (QB → Bool) ℂ)
    (hA : IsMixedStab ρA) (hB : IsMixedStab ρB) (kB lB : ℕ)
    (hkB : (stabOf ρB).ncard = 2 ^ kB) (hnB : Fintype.card QB = kB + lB) :
    1 - 1 / (2 : ℝ) ^ lB ≤
      ensProb (stabScrooge (tensorOp ρA ρB)) (fun P =>
        zStabLocalOf P (leftPart QA QB) = zStabLocalOf (tensorOp ρA ρB) (leftPart QA QB)) := by sorry

end ScroogeSRQC.Main
