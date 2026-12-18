-- Prove2me | Theorems.hex_ab.hex_17.Thm_DeFinettiAnyDist_lemma_2
-- name    : DeFinettiAnyDist.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:01.259777+00:00
-- url     : https://prove2.me/theorems/ab1704f1-1acf-5ec2-bb9c-467a477e8c73
-- title:
--   Lemma 2 — postselected operators average to $p_j\Psi^{(k)}$ in each defect sector
-- statement:
--   **Lemma 2.** Let $|\Psi^{(n)}\rangle\in\operatorname{Sym}^n(\mathcal H)$ be a symmetric pure state, $\dim\mathcal H=D\ge1$, $\Psi^{(k)}=\operatorname{Tr}_{n-k}\Psi^{(n)}$, $\Psi^{(k)}_\phi$ the postselected operator (27), and $d\phi$ the normalized Haar measure on pure states. For every $0\le j\le k\le n$, with $\{p_j\}$ defined in (35),
--   $$d_{n-k}\int\Pi^{(k)}_{\phi,j}\Psi^{(k)}_\phi\,d\phi=d_{n-k}\int\Psi^{(k)}_\phi\Pi^{(k)}_{\phi,j}\,d\phi=p_j\Psi^{(k)},\qquad(37)$$
--   $$d_{n-k}\int\Psi^{(k)}_\phi\,d\phi=\Psi^{(k)}.\qquad(38)$$
--
--   Differences from the source:
--   - encoding: ℋ a finite-dimensional Hilbert space → ℋ = α → ℂ for a nonempty finite index type α (D = card α ≥ 1); reason: standing assumption of Section 3 (p. 10); a Hilbert space carrying states is nonzero
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: the operator-valued integrals → entrywise integrals `matInt`; reason: the integrands are bounded and continuous and the statements are equalities
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Lemma 2, p. 15

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Lemma 2** (arXiv:2609.40343v1, Lemma 2, p. 15). Let `|Ψ^{(n)}⟩ ∈ Sym^n(ℋ)` be a symmetric
pure state, `dim ℋ = D ≥ 1`, `Ψ^{(k)} = Tr_{n-k} Ψ^{(n)}`, `Ψ^{(k)}_φ` the postselected operator
(27), `dφ` the normalized unitarily invariant measure on pure states and `p_j` as in (35). For
every `0 ≤ j ≤ k ≤ n`,
`d_{n-k} ∫ Π^{(k)}_{φ,j} Ψ^{(k)}_φ dφ = d_{n-k} ∫ Ψ^{(k)}_φ Π^{(k)}_{φ,j} dφ = p_j Ψ^{(k)}` (37) and
`d_{n-k} ∫ Ψ^{(k)}_φ dφ = Ψ^{(k)}` (38). -/
theorem lemma_2 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n k j : ℕ) (hjk : j ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (hsym : IsSymVec Ψ) (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) :
    ((symDim (Fintype.card α) (n - k) : ℂ) •
          matInt μφ (fun φ => defectProj k j φ * postsel hkn (proj Ψ) φ) =
        ((pCoef (Fintype.card α) n k j : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)) ∧
      ((symDim (Fintype.card α) (n - k) : ℂ) •
          matInt μφ (fun φ => postsel hkn (proj Ψ) φ * defectProj k j φ) =
        ((pCoef (Fintype.card α) n k j : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)) ∧
      ((symDim (Fintype.card α) (n - k) : ℂ) • matInt μφ (fun φ => postsel hkn (proj Ψ) φ) =
        ptraceLast hkn (proj Ψ)) := by sorry

end DeFinettiAnyDist
