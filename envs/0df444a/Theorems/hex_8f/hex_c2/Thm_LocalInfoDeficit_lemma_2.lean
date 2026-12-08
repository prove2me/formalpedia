-- Prove2me | Theorems.hex_8f.hex_c2.Thm_LocalInfoDeficit_lemma_2
-- name    : LocalInfoDeficit.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:00.769666+00:00
-- url     : https://prove2.me/theorems/8fc20949-870e-5289-9925-dff9af10f2cb
-- title:
--   Lemma 2 — $E^S_r(\rho)-E^S_r(\Lambda\rho)\le S(\Lambda\rho)-S(\rho)$ under local dephasing, for $S$ invariant under product unitaries
-- statement:
--   Let $\mathcal S$ be any set of states invariant under product unitaries $\bigotimes_XU_X$, and let $E^{\mathcal S}_r(\rho)=\inf_{\sigma\in\mathcal S}S(\rho\|\sigma)$. Let $\Lambda(\rho)=\sum_k(P_k\otimes1)\rho(P_k\otimes1)$ be a local dephasing by one party $X$, where $\{P_k\}$ are orthogonal projections on $X$'s space summing to the identity. Then for every state $\rho$, $E^{\mathcal S}_r$ decreases no more than the entropy increases:
--
--   $$
--   E^{\mathcal S}_r(\rho)+S(\rho)\le E^{\mathcal S}_r(\Lambda\rho)+S(\Lambda\rho),
--   $$
--
--   which is (34), $E^{\mathcal S}_r(\rho)-E^{\mathcal S}_r(\Lambda\rho)\le S(\Lambda\rho)-S(\rho)$, in the form (37).
--
--   Differences from the source:
--   - encoding: (34) E^S_r(ρ) − E^S_r(Λρ) ≤ S(Λρ) − S(ρ) → the rearranged form (37) E^S_r(ρ) + S(ρ) ≤ E^S_r(Λρ) + S(Λρ) in EReal; reason: the proof states it so; equivalent whenever E^S_r(Λρ) is finite, and avoids ∞ − ∞ otherwise
--   - generalization: local dephasing (Definition 1: rank-one projectors on the dephased subsystems) → orthogonal projections {P_k} of any rank on party X's space summing to the identity; reason: the proof (eqs. (35)-(36)) treats any set of projectors; rank-one dephasing of some of X's subsystems is the case P_k = |e_k⟩⟨e_k| ⊗ 1
--   - generalization: bipartite state (Alice and Bob), qubits → any finite set of parties, any finite set of elementary subsystems of any dimensions, any allocation; reason: Section VI E (p. 17) states the result for multipartite states; the printed statement is the instance with two parties and qubit subsystems
--   - encoding: relative entropy S(ρ|σ) = trρ log ρ − trρ log σ, possibly infinite → published base-2 `qRelEntropy`, +∞ when supp ρ ⊄ supp σ, values and infima in EReal; reason: Lean convention for the extended value; same instances
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Lemma 2, p. 15

import Mathlib
import Definitions.hex_60.hex_f3.Def_LocalInfoDeficit_LocalDephasing
import Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable

open Matrix

namespace LocalInfoDeficit

/-- **Lemma 2** (arXiv:quant-ph/0410090v1, Lemma 2, p. 15). Let `S` be any set of states invariant under product
unitary transformations `⊗_X U_X`. Then the relative entropy distance `E^S_r(ρ) = inf_{σ∈S} S(ρ‖σ)`
(33) decreases no more than the entropy increases under a local dephasing `Λ`:
`E^S_r(ρ) − E^S_r(Λ(ρ)) ≤ S(Λ(ρ)) − S(ρ)` (34).

Stated in the rearranged form (37) `E^S_r(ρ) + S(ρ) ≤ E^S_r(Λ(ρ)) + S(Λ(ρ))` in `EReal`, as the proof
does. `Λ` is the dephasing `ρ ↦ Σ_k (P_k ⊗ 1) ρ (P_k ⊗ 1)` by one party `X` with orthogonal
projections `P_k` of any rank summing to the identity on `X`'s space. -/
theorem lemma_2 {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (S : Set (Matrix (Sp d) (Sp d) ℂ)) (hS : ∀ σ ∈ S, QAlgorithms.IsDensityMatrix σ)
    (hinv : ∀ σ ∈ S, ∀ W : (X : P) → Matrix (Loc d own X) (Loc d own X) ℂ,
      (∀ X, W X ∈ Matrix.unitaryGroup (Loc d own X) ℂ) →
        tensorLocal own W * σ * (tensorLocal own W)ᴴ ∈ S)
    (X : P) {K : Type} [Fintype K] (Pr : K → Matrix (Loc d own X) (Loc d own X) ℂ)
    (hPr : IsProjFamily Pr) :
    relEntDist S ρ + (QAlgorithms.vnEntropy ρ : EReal) ≤
      relEntDist S (localDephase own X Pr ρ) +
        (QAlgorithms.vnEntropy (localDephase own X Pr ρ) : EReal) := by sorry

end LocalInfoDeficit
