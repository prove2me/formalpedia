-- Prove2me | Theorems.hex_5f.hex_21.Thm_EntPurification_lemma_1
-- name    : EntPurification.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:00.847628+00:00
-- url     : https://prove2.me/theorems/5f21e000-8ff5-5497-8fee-d54669dcabf9
-- title:
--   Lemma 1: the minimum of Eq. (4) is attained with $d_{A'}=d_{AB}$, $d_{B'}=d_{AB}^2$ (and vice versa)
-- statement:
--   Let $\rho$ be a density matrix on $A\otimes B$ and $d_{AB}=d_Ad_B$. There is a purification $\psi$ of $\rho$ with $d_{A'}=d_{AB}$, $d_{B'}=d_{AB}^2$ and $E(\psi)=E_p(\rho)$; and there is one with $d_{A'}=d_{AB}^2$, $d_{B'}=d_{AB}$ and $E(\psi)=E_p(\rho)$. In particular the infimum defining $E_p$ is a minimum.
--
--   Differences from the source:
--   - reading: "d_{A′} = d_{AB} and d_{B′} = d_{AB}² (or vice versa)" → both orientations are asserted (conjunction); reason: the stronger reading; the second follows from the first by the A ↔ B symmetry of E_p
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
-- source:
--   arXiv:quant-ph/0202044v3, Lemma 1, p. 3

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Lemma 1, p. 3.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Lemma 1** (p. 3). Let `d_{AB} = d_A d_B`. The minimum of Eq. (4) is attained by a
purification with `d_{A'} = d_{AB}` and `d_{B'} = d_{AB}²`, and also by one with
`d_{A'} = d_{AB}²` and `d_{B'} = d_{AB}` ("or vice versa", both orientations). -/
theorem lemma_1 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ) :
    (∃ ψ : (A × Fin (Fintype.card A * Fintype.card B)) ×
        (B × Fin ((Fintype.card A * Fintype.card B) ^ 2)) → ℂ,
      IsPurification ρ ψ ∧ entanglement ψ = Ep ρ) ∧
    (∃ ψ : (A × Fin ((Fintype.card A * Fintype.card B) ^ 2)) ×
        (B × Fin (Fintype.card A * Fintype.card B)) → ℂ,
      IsPurification ρ ψ ∧ entanglement ψ = Ep ρ) := by sorry

end EntPurification
