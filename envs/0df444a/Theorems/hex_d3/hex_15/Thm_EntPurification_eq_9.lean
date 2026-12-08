-- Prove2me | Theorems.hex_d3.hex_15.Thm_EntPurification_eq_9
-- name    : EntPurification.eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:05.243723+00:00
-- url     : https://prove2.me/theorems/d315b11f-0c62-547c-b750-726f0c7436b3
-- title:
--   Eq. (9): $E_f(\rho)\le E_p(\rho)$, with equality for pure states
-- statement:
--   For every bipartite density matrix $\rho$, $E_f(\rho)\le E_p(\rho)$; and for every unit vector $\psi$, $E_f(|\psi\rangle\langle\psi|)=E_p(|\psi\rangle\langle\psi|)$.
--
--   Differences from the source:
--   - encoding: entanglement of formation E_f of [8] → Ef ρ = inf over finite decompositions ρ = Σⱼ pⱼ|φⱼ⟩⟨φⱼ| (unit vectors, pⱼ ≥ 0, index Fin k) of Σⱼ pⱼ E(φⱼ); reason: the standard definition; finite decompositions suffice in finite dimension
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
-- source:
--   arXiv:quant-ph/0202044v3, Eq. (9) (Ef ≤ Ep, equality for pure states), p. 3

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Eq. (9), p. 3.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Eq. (9)** (p. 3). `Ef(ρ) ≤ Ep(ρ)` for every bipartite density matrix `ρ`, with equality for
pure states: `Ef(|ψ⟩⟨ψ|) = Ep(|ψ⟩⟨ψ|)` for every unit vector `ψ`. -/
theorem eq_9 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ) :
    Ef ρ ≤ Ep ρ ∧ ∀ ψ : A × B → ℂ, IsUnitVec ψ → Ef (proj ψ) = Ep (proj ψ) := by sorry

end EntPurification
