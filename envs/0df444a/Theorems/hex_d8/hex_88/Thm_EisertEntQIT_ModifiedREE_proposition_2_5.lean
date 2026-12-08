-- Prove2me | Theorems.hex_d8.hex_88.Thm_EisertEntQIT_ModifiedREE_proposition_2_5
-- name    : EisertEntQIT.ModifiedREE.proposition_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:06.370486+00:00
-- url     : https://prove2.me/theorems/d888f316-9df7-593f-9119-9cfade7548b9
-- title:
--   Proposition 2.5 — $E_M=E_R=D_\leftrightarrow$ on pure states, and $E_M=E_R$ for Bell diagonal states and the two-qubit classes (ii)–(v)
-- statement:
--   For every pure state $|\psi\rangle\langle\psi|\in\mathcal S(\mathbb C^N\otimes\mathbb C^N)$,
--   $$E_M(|\psi\rangle\langle\psi|)=E_R(|\psi\rangle\langle\psi|)=D_\leftrightarrow(|\psi\rangle\langle\psi|).\qquad(2.37)$$
--   In $\mathcal H=\mathbb C^2\otimes\mathbb C^2$ also $E_M(\sigma)=E_R(\sigma)$ for
--   (i) Bell diagonal states,
--   (ii) $\sigma=\lambda|\phi^+\rangle\langle\phi^+|+(1-\lambda)|01\rangle\langle01|$,
--   (iii) $\sigma=\lambda|\phi^+\rangle\langle\phi^+|+(1-\lambda)|00\rangle\langle00|$,
--   (iv) $\sigma=\lambda|00\rangle\langle00|+\mu|00\rangle\langle11|+\mu^*|11\rangle\langle00|+(1-\lambda)|11\rangle\langle11|$, and
--   (v) $\sigma=a|00\rangle\langle00|+b|00\rangle\langle11|+b^*|11\rangle\langle00|+(1-2a)|01\rangle\langle01|+a|11\rangle\langle11|$,
--   where $\lambda\in[0,1]$, $\mu\in\mathbb C$ with $\lambda(1-\lambda)-|\mu|^2\ge0$, and $a\in[0,1/2]$, $b\in\mathbb C$ with $a^2-|b|^2\ge0$.
--
--   Here $E_R$ is the relative entropy of entanglement (2.9), $E_M$ the modified one (2.28), and $D_\leftrightarrow$ the LOCC-distillable entanglement of footnote 2. The book observes $E_M\ge E_R\ge D_\leftrightarrow$ in general; the proposition says that for these states the restriction to locally identical separable states loses nothing.
--
--   Differences from the source:
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; the +∞ convention is the one the book uses for E_1 (p. 33)
--   - encoding: min over D(H) and D_σ(H) → infimum (⨅) in EReal; reason: the book's minima are attained (compact sets, lower semicontinuous S), so the minimum and the infimum coincide; the infimum of an empty set is +∞ and does not occur for states
--   - encoding: H = ℂ^N ⊗ ℂ^N, states S(H) → matrices indexed by Fin N × Fin N (Alice first), states = WildeQIT.IsDensityOperator (PSD, trace one); reason: Lean convention for finite-dimensional systems; same instances
--   - reading: D↔(σ): "the maximum number D_C(σ) such that there exists a sequence of generalized measurements from C …" with C = LOCC (footnote 2) → distillableLOCC σ = supremum in EReal of the D with IsLOCCDistillable σ D; reason: the maximum, where it exists, is this supremum; the supremum avoids presupposing attainment
--   - encoding: generalized measurements from the class of LOCC operations ("any number of rounds of performing measurements and communicating the results", p. 14) → IsLOCCMeasurement: finite-round protocol trees of complete local Kraus instruments of either party with outcome-dependent continuation; outcomes are the leaves, output ℂ^{d_i} ⊗ ℂ^{d_i}; reason: the LOCC class of Chapter 1; merging leaves with equal output dimension does not change (2.6)–(2.7), which are linear in p_i and p_iF_i
--   - encoding: Bell diagonal states: states diagonal in the Bell basis (footnote 7) → IsBellDiagonal σ: a density operator with σ = ∑_k l_k |β_k⟩⟨β_k| for real l_k; reason: same set; positivity and trace one make l a probability vector
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.5, pp. 28–29

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures
import Definitions.hex_f9.hex_2a.Def_EisertEntQIT_ModifiedREE_Distillable
import Definitions.hex_82.hex_8a.Def_EisertEntQIT_ModifiedREE_TwoQubit

namespace EisertEntQIT.ModifiedREE

open WildeQIT

/-- **Proposition 2.5** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 2.5, pp. 28–29, PDF 38–39): "For pure states
`|ψ⟩⟨ψ| ∈ S(ℂ^N ⊗ ℂ^N)`, `E_M(|ψ⟩⟨ψ|) = E_R(|ψ⟩⟨ψ|) = D↔(|ψ⟩⟨ψ|)` (2.37). In `H = ℂ² ⊗ ℂ²` also
`E_M(σ) = E_R(σ)` for (i) Bell diagonal states, (ii) `σ = λ|φ⁺⟩⟨φ⁺| + (1 − λ)|01⟩⟨01|`,
(iii) `σ = λ|φ⁺⟩⟨φ⁺| + (1 − λ)|00⟩⟨00|`,
(iv) `σ = λ|00⟩⟨00| + μ|00⟩⟨11| + μ*|11⟩⟨00| + (1 − λ)|11⟩⟨11|`, and
(v) `σ = a|00⟩⟨00| + b|00⟩⟨11| + b*|11⟩⟨00| + (1 − 2a)|01⟩⟨01| + a|11⟩⟨11|`, where `λ ∈ [0, 1]`,
`μ ∈ ℂ` with `λ(1 − λ) − |μ|² ≥ 0`, and `a ∈ [0, 1/2]`, `b ∈ ℂ` with `a² − |b|² ≥ 0`."

`E_R` is (2.9), `E_M` is (2.28), `D↔` the LOCC-distillable entanglement of footnote 2. -/
theorem proposition_2_5 :
    (∀ (N : ℕ) (ψ : Fin N × Fin N → ℂ), IsUnitVector ψ →
      modRelEnt (pureState ψ) = relEntEnt (pureState ψ) ∧
        relEntEnt (pureState ψ) = distillableLOCC (pureState ψ)) ∧
    (∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsBellDiagonal σ →
      modRelEnt σ = relEntEnt σ) ∧
    (∀ l : ℝ, 0 ≤ l → l ≤ 1 → modRelEnt (classII l) = relEntEnt (classII l)) ∧
    (∀ l : ℝ, 0 ≤ l → l ≤ 1 → modRelEnt (classIII l) = relEntEnt (classIII l)) ∧
    (∀ (l : ℝ) (μ : ℂ), 0 ≤ l → l ≤ 1 → 0 ≤ l * (1 - l) - ‖μ‖ ^ 2 →
      modRelEnt (classIV l μ) = relEntEnt (classIV l μ)) ∧
    (∀ (a : ℝ) (b : ℂ), 0 ≤ a → a ≤ 1 / 2 → 0 ≤ a ^ 2 - ‖b‖ ^ 2 →
      modRelEnt (classV a b) = relEntEnt (classV a b)) := by sorry

end EisertEntQIT.ModifiedREE
