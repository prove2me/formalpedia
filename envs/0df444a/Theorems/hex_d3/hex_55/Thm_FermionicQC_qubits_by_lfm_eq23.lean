-- Prove2me | Theorems.hex_d3.hex_55.Thm_FermionicQC_qubits_by_lfm_eq23
-- name    : FermionicQC.qubits_by_lfm_eq23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:19.011469+00:00
-- url     : https://prove2.me/theorems/d355f2b6-b021-530e-8a9d-11bfad7172d9
-- title:
--   Sec. 5, Eq. (23) (p. 11) — Eq. (23): qubits simulated by pairs of LFMs at constant cost
-- statement:
--   Let $E|n_0\rangle\otimes\dots\otimes|n_{m-1}\rangle=|n_0,n_0,\dots,n_{m-1},n_{m-1}\rangle$ (23). For every $p$-qubit operator $X$ let $X'=E_pXE_p^\dagger+(I-E_pE_p^\dagger)$ on $2p$ LFMs. Then $X'$ preserves the parity (and is unitary when $X$ is), and for distinct qubits $j_0,\dots,j_{p-1}<m$: $X'\{2j_0,2j_0+1,\dots,2j_{p-1},2j_{p-1}+1\}E=X'[2j_0,2j_0+1,\dots]E=E\,X[j_0,\dots,j_{p-1}]$: the qubit and LFM applications of $X'$ agree on the code subspace and both represent $X[j_0,\dots,j_{p-1}]$, one fermionic gate per qubit gate.
--
--   Differences from the source:
--   - generalization: each two-qubit operator X → every p-qubit operator X, p arbitrary; reason: the source's case is p = 2
--   - reading: 'X is represented by a four-qubit operator X′' → X′ = E X E† + (I − E E†); reason: the paper does not specify X′ off the code subspace; this choice is parity-preserving and unitary for unitary X
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 5, Eq. (23) (p. 11)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 5, Eq. (23) (p. 11).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 5, Eq. (23)** (p. 11; goal). Under the pair encoding `E : |n_0⟩ ⊗ ⋯ ⊗ |n_{m-1}⟩ ↦ |n_0,n_0, …, n_{m-1},n_{m-1}⟩`,
every `p`-qubit operator `X` is represented by the `2p`-LFM operator `X′ = E X E† + (I - E E†)`, which preserves the
parity (and is unitary when `X` is); its qubit and LFM applications to the pairs of the distinct qubits
`j_0, …, j_{p-1}` act the same way on the code subspace and both represent `X[j_0, …, j_{p-1}]`:
`X′{2j_0, 2j_0+1, …} E = X′[2j_0, 2j_0+1, …] E = E X[j_0, …, j_{p-1}]`. -/
theorem qubits_by_lfm_eq23 (m p : ℕ) (j : Fin p → Fin m) (hj : Function.Injective j) (X : Op p) :
    IsParityPreserving (pairLift X) ∧
    (X ∈ unitary (Op p) → pairLift X ∈ unitary (Op (2 * p))) ∧
    lfmApply (pairLift X) (pairPositions j) * pairEncode m = qubitApply (pairLift X) (pairPositions j) * pairEncode m ∧
    qubitApply (pairLift X) (pairPositions j) * pairEncode m = pairEncode m * qubitApply X j := by sorry

end FermionicQC
