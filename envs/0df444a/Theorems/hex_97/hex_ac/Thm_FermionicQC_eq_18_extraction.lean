-- Prove2me | Theorems.hex_97.hex_ac.Thm_FermionicQC_eq_18_extraction
-- name    : FermionicQC.eq_18_extraction
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:23.870476+00:00
-- url     : https://prove2.me/theorems/97accca8-d7d2-5e4e-bac5-84d07cdb318f
-- title:
--   Sec. 5, Eq. (18) (p. 9) — Eq. (18): applying X[−2,−1] after extracting two LFMs equals X{j,k}
-- statement:
--   The extraction $\{\Leftarrow j\}:H\to B\otimes H$, $|n\rangle\mapsto(-1)^{n_j\sum_{s<j}n_s}|n_j\rangle\otimes|n_0,\dots,0,\dots,n_{m-1}\rangle$ (17), is a unitary embedding, and for LFMs $j\ne k$ and every parity-preserving two-LFM operator $X$: $X[-2,-1]\,(I_B\otimes\{\Leftarrow k\})\{\Leftarrow j\}=(I_B\otimes\{\Leftarrow k\})\{\Leftarrow j\}\,X\{j,k\}$, positions $-2,-1$ being the two new leftmost qubits.
--
--   Differences from the source:
--   - encoding: positions −2, −1 → the two new leftmost qubits 0, 1 of B ⊗ B ⊗ H; reason: indexing
--   - reading: 'applying the gate X' (a two-LFM gate) → X parity-preserving; reason: LFM gates are physical; the extraction sign makes (18) false for odd X
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 5, Eq. (18) (p. 9)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 5, Eq. (18) (p. 9).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 5, Eq. (18)** (p. 9). The extraction `{⇐j} : H → B ⊗ H` of Eq. (17) is a unitary embedding, and for a
parity-preserving two-LFM operator `X` and LFMs `j ≠ k`,
`X[-2,-1] (I_B ⊗ {⇐k}) {⇐j} = (I_B ⊗ {⇐k}) {⇐j} X{j,k}` (positions `-2, -1` are the two new leftmost qubits). -/
theorem eq_18_extraction (m : ℕ) :
    (∀ j : Fin m, (extract m j)ᴴ * extract m j = 1) ∧
    ∀ (j k : Fin m), j ≠ k → ∀ X : Op 2, IsParityPreserving X →
      qubitApply X ![(0 : Fin (m + 1 + 1)), 1] * (frontId (extract m k) * extract m j) =
        frontId (extract m k) * extract m j * lfmApply X ![j, k] := by sorry

end FermionicQC
