-- Prove2me | Theorems.hex_c8.hex_ff.Thm_DCPSim_lemma_4
-- name    : DCPSim.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:39.011134+00:00
-- url     : https://prove2.me/theorems/c8ff69af-1c71-58dd-8f17-49300afdb684
-- title:
--   Lemma 4 — atomic states with intersecting supports agree up to a unimodular scalar
-- statement:
--   Let $G\le D_n$. If $\psi_1,\psi_2\in\mathrm{Fix}(G)$ are atomic (states whose support is a single coset of $X(G)$) and $\operatorname{supp}\psi_1\cap\operatorname{supp}\psi_2\ne\emptyset$, then $\psi_2=\lambda\psi_1$ for some $\lambda\in\mathbb C$ with $|\lambda|=1$.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: X(G) = π(G) (Eq. (4.16)) → XG G = F_2-span of π(G), with π read off the normal form (piX); reason: for G ≤ D_n, π is a homomorphism (Proposition D.1), so π(G) is already a subspace and the span equals π(G)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Lemma 4, p. 11

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Lemma 4, p. 11. Let `G ≤ D_n`. If `ψ₁, ψ₂ ∈ Fix(G)` are atomic and
`supp ψ₁ ∩ supp ψ₂ ≠ ∅`, then `ψ₂ = λψ₁` for some scalar `λ` with `|λ| = 1`. -/
theorem lemma_4 {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) (ψ₁ ψ₂ : Bits n → ℂ)
    (h₁ : IsAtomic G ψ₁) (h₂ : IsAtomic G ψ₂) (hint : (supp ψ₁ ∩ supp ψ₂).Nonempty) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ ψ₂ = l • ψ₁ := by sorry

end DCPSim
