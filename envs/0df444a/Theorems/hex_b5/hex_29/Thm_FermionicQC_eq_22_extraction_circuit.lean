-- Prove2me | Theorems.hex_b5.hex_29.Thm_FermionicQC_eq_22_extraction_circuit
-- name    : FermionicQC.eq_22_extraction_circuit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:53.257477+00:00
-- url     : https://prove2.me/theorems/b529c4f1-7b3e-5207-8579-7117d4af12c8
-- title:
--   Sec. 5, Eq. (22) (pp. 10-11) — Eq. (22): the extraction {⇐j} in the encoding (19) costs at most 3⌈log₂ m⌉+2 gates
-- statement:
--   For $j<m$, $U'=\prod_{s\in L(j)}\Lambda(\sigma^z)[-1,s]\prod_{k\succeq j,\,k<m}\Lambda(\sigma^x)[-1,k]\prod_{s\in K(j)\cup\{j\}}\Lambda(\sigma^x)[s,-1]$ (rightmost group first) satisfies $(I_B\otimes J)\{\Leftarrow j\}|\xi\rangle=U'(|0\rangle\otimes J|\xi\rangle)$ for every $\xi\in H$, and has at most $3\lceil\log_2m\rceil+2$ factors.
--
--   Differences from the source:
--   - generalization: 'This requires O(log m) operations' → at most 3⌈log₂ m⌉ + 2 gates; reason: explicit: |K(j) ∪ {j}| ≤ ⌈log₂ m⌉ + 1, |{k ⪰ j}| ≤ ⌈log₂ m⌉ + 1, |L(j)| ≤ ⌈log₂ m⌉
--   - encoding: position −1 and code qubit s → qubit 0 and qubit s + 1 of m + 1 qubits; factors within a group (which commute) in increasing order; reason: indexing
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 5, Eq. (22) (pp. 10-11)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 5, Eq. (22) (pp. 10-11).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 5, Eq. (22)** (pp. 10-11; `O(log m)` made explicit). The operator
`U′ = ∏_{s ∈ L(j)} Λ(σ^z)[-1,s] ∏_{k ⪰ j} Λ(σ^x)[-1,k] ∏_{s ∈ K(j) ∪ {j}} Λ(σ^x)[s,-1]` satisfies
`(I_B ⊗ J) {⇐j} |ξ⟩ = U′ (|0⟩ ⊗ J|ξ⟩)` for every `|ξ⟩ ∈ H`, and has at most `3⌈log₂ m⌉ + 2` factors. -/
theorem eq_22_extraction_circuit (m : ℕ) (j : Fin m) :
    (∀ ξ : Qubits m → ℂ, frontId (bkEncode m) *ᵥ (extract m j *ᵥ ξ) =
      (bkExtractCircuit m j).prod *ᵥ zeroFront (bkEncode m *ᵥ ξ)) ∧
    (bkExtractCircuit m j).length ≤ 3 * Nat.clog 2 m + 2 := by sorry

end FermionicQC
