-- Prove2me | Theorems.hex_db.hex_14.Thm_EisertEntQIT_Transformations_proposition_3_12
-- name    : EisertEntQIT.Transformations.proposition_3_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:01.262739+00:00
-- url     : https://prove2.me/theorems/db1413c9-2f67-5ef4-9ec9-2efab1896da2
-- title:
--   Proposition 3.12 — there are a mixed σ and a pure |φ⟩⟨φ| with F_ELOCC(σ, |φ⟩⟨φ|) > F_LOCC(σ, |φ⟩⟨φ|)
-- statement:
--   There exist a mixed state $\sigma$ and a pure state $|\varphi\rangle\langle\varphi|$ on $\mathcal H=\mathbb C^5\otimes\mathbb C^5$ such that the maximal attainable fidelity under ELOCC, $F_{\rm ELOCC}(\sigma,|\varphi\rangle\langle\varphi|)=\max_{\rho\in S^\sigma_{\rm ELOCC}(\mathcal H)}\langle\varphi|\rho|\varphi\rangle$ (Eq. (3.65)), is strictly larger than the maximal attainable fidelity under LOCC, $F_{\rm LOCC}(\sigma,|\varphi\rangle\langle\varphi|)=\max_{\rho\in S^\sigma_{\rm LOCC}(\mathcal H)}\langle\varphi|\rho|\varphi\rangle$ (Eq. (3.66)). Here $S^\sigma_{\rm LOCC}(\mathcal H)$, $S^\sigma_{\rm ELOCC}(\mathcal H)$ are the sets of states $\rho$ with $\sigma\to\rho$ under LOCC, resp. ELOCC.
--
--   Differences from the source:
--   - generalization: there exist mixed states σ and pure states |φ⟩⟨φ| (in the chapter's H) → σ and |φ⟩ on H = ℂ⁵ ⊗ ℂ⁵; reason: the proof works on ℂ⁵ ⊗ ℂ⁵ (Eqs. (3.67)-(3.68)); existence on this fixed space implies the book's existence claim
--   - encoding: σ a mixed state → σ a density matrix not of the form |v⟩⟨v|; reason: mixed = not pure; the same states
--   - encoding: F_LOCC, F_ELOCC defined as max over S^σ_LOCC(H), S^σ_ELOCC(H) (Eqs. (3.31), (3.65)) → sSup of the attainable values ⟨φ|ρ|φ⟩; reason: the sets are nonempty and bounded by 1; the book asserts the maximum is attained (pp. 61, 69), and then sSup is that maximum
--   - encoding: σ → ρ under ELOCC: a Hilbert space K = K_A ⊗ K_B and a pure state ω with σ ⊗ ω → ρ ⊗ ω under LOCC (Eqs. (3.32)-(3.33)) → ELOCCReach: finite types K_A, K_B, a unit vector w, LOCCReach (σ ⊗ |w⟩⟨w|) (ρ ⊗ |w⟩⟨w|) on (H_A ⊗ K_A) ⊗ (H_B ⊗ K_B); reason: finite-dimensional catalysts, as throughout the chapter; the book's "ω ∈ S(H)" (p. 62) is read ω ∈ S(K)
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.12, p. 67

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.12** (Eisert, arXiv:quant-ph/0610253v1, pp. 67-68, PDF 77-78). There exist a
mixed state `σ` and a pure state `|φ⟩⟨φ|` (on `H = ℂ⁵ ⊗ ℂ⁵`, as in the proof) such that the
maximal attainable fidelity under ELOCC, `F_ELOCC(σ, |φ⟩⟨φ|) = max_{ρ ∈ S^σ_ELOCC(H)} ⟨φ|ρ|φ⟩`
(Eq. (3.65)), is strictly larger than the maximal attainable fidelity under LOCC,
`F_LOCC(σ, |φ⟩⟨φ|) = max_{ρ ∈ S^σ_LOCC(H)} ⟨φ|ρ|φ⟩` (Eq. (3.66)). -/
theorem proposition_3_12 :
    ∃ (σ : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ) (φ : EuclideanSpace ℂ (Fin 5 × Fin 5)),
      IsDensityMatrix σ ∧ (¬ ∃ v : EuclideanSpace ℂ (Fin 5 × Fin 5), σ = pureDensity v) ∧
      ‖φ‖ = 1 ∧ FLOCC σ φ < FELOCC σ φ := by sorry

end EisertEntQIT.Transformations
