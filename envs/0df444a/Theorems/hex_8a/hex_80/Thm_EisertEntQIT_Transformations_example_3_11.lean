-- Prove2me | Theorems.hex_8a.hex_80.Thm_EisertEntQIT_Transformations_example_3_11
-- name    : EisertEntQIT.Transformations.example_3_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:13:31.714753+00:00
-- url     : https://prove2.me/theorems/8a80c0aa-b63e-5281-ad10-ccb7e71445ae
-- title:
--   Example 3.11 — σ genuinely mixed, σ ↛ ρ under LOCC (via Lemma 3.3), σ ⊗ ω → ρ ⊗ ω under LOCC for the catalyst of Eq. (3.62)
-- statement:
--   On $\mathcal H=\mathbb C^5\otimes\mathbb C^5$ let $|\psi\rangle$, $|\varphi\rangle$, $|\phi\rangle$ be the vectors of Eqs. (3.56)-(3.58), $\sigma=\lambda|\psi\rangle\langle\psi|+(1-\lambda)|55\rangle\langle55|$, $\rho=\mu|\varphi\rangle\langle\varphi|+(1-\mu)|55\rangle\langle55|$ with $\mu=0.95\lambda$, $\chi=\Pi|\psi\rangle\langle\psi|\Pi$ with $\Pi=1-|55\rangle\langle55|$, and $\omega=|w\rangle\langle w|$, $|w\rangle=\sqrt{0.4}|66\rangle+\sqrt{0.6}|77\rangle$ (Eq. (3.62)). For every $\lambda\in(0,1)$:
--   1. $\sigma$ is genuinely mixed;
--   2. $\chi/\mathrm{tr}[\chi]=|\phi\rangle\langle\phi|$;
--   3. $\mathrm{tr}_A[\chi]/\mathrm{tr}[\chi]\not\prec\mathrm{tr}_A[|\varphi\rangle\langle\varphi|]$ (Eq. (3.59));
--   4. $\sigma\not\to\rho$ under LOCC (Eq. (3.60));
--   5. $\mathrm{tr}_A[|\phi\rangle\langle\phi|\otimes\omega]\prec\mathrm{tr}_A[|\varphi\rangle\langle\varphi|\otimes\omega]$ (Eq. (3.63), $\mathrm{tr}_A$ over Alice's $\mathcal H_A\otimes\mathcal K_A$);
--   6. $\sigma\otimes\omega\to\rho\otimes\omega$ under LOCC;
--   7. $\sigma\to\rho$ under ELOCC.
--
--   Differences from the source:
--   - reading: χ/tr[χ] = |η⟩⟨η|, where |ϕ⟩ = … (3.58) → χ/tr[χ] = |ϕ⟩⟨ϕ| with |ϕ⟩ of (3.58); reason: the sentence defines |ϕ⟩ and never |η⟩ (typo); indeed Π|ψ⟩ = √0.95 |ϕ⟩
--   - reading: catalyst ω = (√0.4|66⟩ + √0.6|77⟩)(…) (Eq. (3.62)) → ex311Omega on a separate system K = ℂ² ⊗ ℂ² (|6⟩ ↦ 0, |7⟩ ↦ 1); reason: the catalyst is a pure state of another bipartite system (p. 62), not of ℂ⁵ ⊗ ℂ⁵
--   - reading: protocol step 1: E_1 = A_1 ⊗ 1_B, E_2 = A_1 ⊗ 1_B, A_1 = Σ_{i≤4}|ii⟩⟨ii|, A_2 = |55⟩⟨55| (Eq. (3.61)) → not part of the statement; clause 6 states σ ⊗ ω → ρ ⊗ ω under LOCC, which the protocol (read E_2 = A_2 ⊗ 1_B, A_1 = Σ_{i≤4}|i⟩⟨i|, A_2 = |5⟩⟨5| on H_A) proves; reason: typos in the protocol, which is the proof of the ELOCC claim; A_1†A_1 + A_2†A_2 = 1_A requires operators on H_A
--   - reading: "These states are included in the sets of states considered in Lemma 3.3, and this lemma can be applied" → not a separate clause; clauses 2-4 state what the application of Lemma 3.3 yields; reason: a remark on the route of the argument (η = ξ = |5⟩, μ = λ tr χ with tr χ = 0.95), not a claim about σ and ρ
--   - encoding: basis |1⟩, …, |5⟩ of ℂ⁵ and decimal coefficients → Fin 5 with |i⟩ ↦ i − 1; exact reals 0.38, 0.095, …; reason: Lean convention; the same states
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 3.11, p. 66

import Mathlib
import Definitions.hex_99.hex_15.Def_EisertEntQIT_Transformations_Example311

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Example 3.11** (Eisert, arXiv:quant-ph/0610253v1, pp. 66-67, PDF 76-77). On
`H = ℂ⁵ ⊗ ℂ⁵`, for every `λ ∈ (0, 1)` let `σ = λ|ψ⟩⟨ψ| + (1 − λ)|55⟩⟨55|` and
`ρ = μ|φ⟩⟨φ| + (1 − μ)|55⟩⟨55|`, `μ = 0.95λ`, with `|ψ⟩`, `|φ⟩` of Eqs. (3.56)-(3.57). Then:
`σ` is genuinely mixed; `χ/tr[χ] = |ϕ⟩⟨ϕ|` with `|ϕ⟩` of Eq. (3.58) (`χ = Π|ψ⟩⟨ψ|Π`,
`Π = 1 − |55⟩⟨55|`); `tr_A[χ]/tr[χ] ⊀ tr_A[|φ⟩⟨φ|]` (Eq. (3.59)); `σ ↛ ρ` under LOCC
(Eq. (3.60)); with the catalyst `ω` of Eq. (3.62), `tr_A[|ϕ⟩⟨ϕ| ⊗ ω] ≺ tr_A[|φ⟩⟨φ| ⊗ ω]`
(Eq. (3.63)) and `σ ⊗ ω → ρ ⊗ ω` under LOCC, so `σ → ρ` under ELOCC. -/
theorem example_3_11 (t : ℝ) (ht : 0 < t ∧ t < 1) :
    IsGenuinelyMixed (ex311Sigma t) ∧
    ((ex311Chi.trace)⁻¹ • ex311Chi = pureDensity ex311Varphi) ∧
    ¬ Majorized ((ex311Chi.trace)⁻¹ • traceLeft ex311Chi) (traceLeft (pureDensity ex311Phi)) ∧
    ¬ LOCCReach (ex311Sigma t) (ex311Rho t) ∧
    Majorized (traceLeft (catTensor (pureDensity ex311Varphi) (pureDensity ex311Omega)))
      (traceLeft (catTensor (pureDensity ex311Phi) (pureDensity ex311Omega))) ∧
    LOCCReach (catTensor (ex311Sigma t) (pureDensity ex311Omega))
      (catTensor (ex311Rho t) (pureDensity ex311Omega)) ∧
    ELOCCReach (ex311Sigma t) (ex311Rho t) := by sorry

end EisertEntQIT.Transformations
