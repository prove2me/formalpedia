-- Prove2me | Theorems.hex_66.hex_73.Thm_OptLindbladSim_lemma_3_1
-- name    : OptLindbladSim.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:50.348484+00:00
-- url     : https://prove2.me/theorems/6673509b-ac67-54e3-b7e2-22895ade2782
-- title:
--   Lemma 3.1 — one-query transducer for a rational step: G((|0⟩⊗ψ) ⊕ Ωγψ) = W_δψ ⊕ γψ, γ†γ ⪯ αδI, with G of (53) and γ of (44)
-- statement:
--   Let $\delta\ge0$, $\alpha_H,\alpha_B>0$, $\kappa=\sqrt{\delta\alpha_H/2}$, $\beta=\sqrt\delta\,\alpha_B/2$ and $\alpha=\alpha_H+\alpha_B^2$. The operator $G$ of (53) on $(\mathcal H_E\otimes\mathcal H_S)\oplus\mathcal H_{\rm priv}$, which depends only on $\kappa,\beta$, is unitary, and for every $H$, $B$ and every oracle pair $(U_H,U_B)$ satisfying (4)-(5), the catalyst $\gamma:\mathcal H_S\to\mathcal H_{\rm priv}$ of (44) satisfies $G\bigl((|0\rangle_E\otimes\psi)\oplus\Omega\gamma\psi\bigr)=W_\delta\psi\oplus\gamma\psi$ for every $\psi$ (42) and $\gamma^\dagger\gamma\preceq\alpha\delta I$ (43).
--
--   $G$ is fixed before $H$, $B$ and the oracles; $\gamma$ depends on them.
--
--   Differences from the source:
--   - generalization: "there exist a unitary G, depending only on κ, β, and a linear map γ" → the explicit G of (53) (Gmat with κ, β of (40)) and the explicit γ of (44) (gammaMap); reason: these are the witnesses constructed in the proof (pp. 15-19); stating them implies the existential with the same quantifier order (G before the oracles, γ after)
--   - generalization: H_S = (ℂ²)^{⊗s}, ancilla registers A_H, A_B of qubits with |0⟩ = |0…0⟩ → arbitrary finite index types ι, AH, AB with distinguished basis states oH, oB; reason: the argument never uses the qubit structure; the qubit registers are the instance ι = Bits s, AH = Bits a_H, AB = Bits a_B
--   - encoding: vector identities "for every ψ" → matrix identities between the corresponding linear maps (Matrix.fromRows stacks the components of a direct sum); reason: a linear identity holds for every ψ exactly when the matrices agree
--   - encoding: γ†γ ⪯ αδI (Loewner order) → (αδ·I − γ†γ).PosSemidef; reason: definition of the Loewner order
--   - encoding: δ = t/J, a time step (t ≥ 0) → a real parameter δ ≥ 0; reason: every δ ≥ 0 is t/J for t = Jδ ≥ 0; the item states no bound on δ beyond the one printed
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Lemma 3.1, p. 15

import Definitions.hex_26.hex_af.Def_OptLindbladSim_LocalTransducer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Lemma 3.1 (One-query transducer for a rational step), arXiv:2609.18757v2, p. 15, with the
explicit witnesses of its proof: the unitary `G` of (53), which depends only on `κ, β` of (40), and
for every `H`, `B` and oracle pair satisfying (4)-(5) the catalyst `γ` of (44) satisfy
`G((|0⟩_E ⊗ ψ) ⊕ Ωγψ) = W_δψ ⊕ γψ` for every `ψ` (42) and `γ†γ ⪯ αδ I` (43). -/
theorem lemma_3_1 {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (oH : AH) (oB : AB)
    (δ αH αB : ℝ) (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB) :
    unitary (Gmat (ι := ι) (m := m) oH oB (kappa δ αH) (betaP δ αB)) ∧
    ∀ (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)),
      IsHermBlockEnc oH αH UH H → IsJumpEnc oB αB UB L →
      Gmat oH oB (kappa δ αH) (betaP δ αB) *
          Matrix.fromRows zeroE (omega UH UB * gammaMap oH oB δ αH αB H L UH UB) =
        Matrix.fromRows (Wdel δ H L) (gammaMap oH oB δ αH αB H L UH UB) ∧
      (((alphaTot αH αB * δ : ℝ) : ℂ) • (1 : Op ι) -
        (gammaMap oH oB δ αH αB H L UH UB)ᴴ * gammaMap oH oB δ αH αB H L UH UB).PosSemidef := by sorry

end OptLindbladSim
