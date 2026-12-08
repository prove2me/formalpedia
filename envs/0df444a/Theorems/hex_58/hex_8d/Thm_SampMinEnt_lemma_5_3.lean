-- Prove2me | Theorems.hex_58.hex_8d.Thm_SampMinEnt_lemma_5_3
-- name    : SampMinEnt.lemma_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:12:24.599514+00:00
-- url     : https://prove2.me/theorems/588d35fd-82d8-58fd-a91b-cefc3284bc6a
-- title:
--   Lemma 5.3 (corrected: $\sigma=\sigma_B$), p. 19 — monotony of $H(A|BC)$, $H(A|B)_{\rho/\sigma}$, $H(\emptyset|B)_{\rho/\sigma}$ under projections on $C$
-- statement:
--   Let $|\Psi_{ABC}\rangle$ be a vector, $Q_C$ an operator on $C$, $|\Psi'\rangle=Q_C|\Psi\rangle$, $\rho=|\Psi\rangle\langle\Psi|$, $\rho'=|\Psi'\rangle\langle\Psi'|$. Then $H(A|BC)_{\rho'}\ge H(A|BC)_\rho$. If $Q_C$ is a projector, then for every nonnegative $\sigma_B$ with $\operatorname{supp}\rho_B\subseteq\operatorname{supp}\sigma_B$: $H(A|B)_{\rho'/\sigma}\ge H(A|B)_{\rho/\sigma}$ and $H(\emptyset|B)_{\rho'/\sigma}\ge H(\emptyset|B)_{\rho/\sigma}$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - correction: for arbitrary σ = σ_C → for every σ_B ≥ 0 on B; reason: typo: H(A|B)_{ρ/σ} conditions on B, the proof writes ρ′_AB ≤ ρ_AB ≤ 2^{−H}σ_B, and Lemma 6.3(v) applies the lemma with B = E to σ_E (p. 28); an operator on C cannot enter H(A|B)_{ρ/σ}
--   - generalization: |Ψ_ABC⟩ a pure state → any vector (not necessarily normalised); reason: the lemma is applied to subnormalised split states (Lemma 6.3(v)); unit vectors are a special case
--   - encoding: supp ρ ⊆ supp σ assumed throughout (footnote 14) → an explicit hypothesis SuppLE; reason: the standing assumption of footnote 14 written as a binder
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 5.3, p. 19 (PDF 19)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 5.3 (Monotony under projections), p. 19: "Let |Ψ_ABC⟩ be
a pure state, let Q_C be an operator on C and let |Ψ′_ABC⟩ = Q_C|Ψ_ABC⟩. Let ρ_ABC and ρ′_ABC be the
corresponding density operators. Then H(A|BC)_{ρ′} ≥ H(A|BC)_ρ. Furthermore, if Q_C is a
projector, then H(A|B)_{ρ′/σ} ≥ H(A|B)_{ρ/σ} and H(∅|B)_{ρ′/σ} ≥ H(∅|B)_{ρ/σ} for arbitrary
σ = σ_C."
Typo: σ is an operator on B (the entropies condition on B; the proof uses ρ′_AB ≤ ρ_AB ≤ 2^{−H}σ_B,
and Lemma 6.3(v) applies the lemma with B = E to σ_E).
-/

namespace SampMinEnt

/-- Lemma 5.3 (corrected: `σ = σ_B` for the printed `σ_C`), for any vector `|Ψ_ABC⟩`. -/
theorem lemma_5_3 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (Ψ : a × (b × c) → ℂ) (Q : Matrix c c ℂ) :
    let Ψ' : a × (b × c) → ℂ := (idTensor (a := a) (idTensor (a := b) Q)) *ᵥ Ψ
    condEntSelf (proj Ψ) ≤ condEntSelf (proj Ψ') ∧
      (IsProj Q → ∀ σ : Matrix b b ℂ, σ.PosSemidef →
        SuppLE (ptraceLeft (ptraceRight (assocL (proj Ψ)))) σ →
          condEnt (ptraceRight (assocL (proj Ψ))) σ ≤ condEnt (ptraceRight (assocL (proj Ψ'))) σ ∧
          emptyEnt (ptraceLeft (ptraceRight (assocL (proj Ψ)))) σ ≤
            emptyEnt (ptraceLeft (ptraceRight (assocL (proj Ψ')))) σ) := by sorry

end SampMinEnt
