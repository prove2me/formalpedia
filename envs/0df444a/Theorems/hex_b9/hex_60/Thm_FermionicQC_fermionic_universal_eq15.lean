-- Prove2me | Theorems.hex_b9.hex_60.Thm_FermionicQC_fermionic_universal_eq15
-- name    : FermionicQC.fermionic_universal_eq15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:06.516717+00:00
-- url     : https://prove2.me/theorems/b96030b5-7824-5abd-a1c9-b20bfc0e3c6b
-- title:
--   Sec. 4, Eq. (15) (p. 8) — Eq. (15): universal sets of fermionic gates
-- statement:
--   Applied to distinct LFMs as LFM gate applications $X\{j_0,\dots\}$, each of the following gate sets is universal for parity-preserving unitaries (any precision, ancilla LFMs in $|0\rangle$ padded on the right and returned to $|0\rangle$, up to an overall phase): (a) the gates (13), $\exp(\tfrac{i\pi}4a_0^\dagger a_0)$ and $\exp(i\pi a_0^\dagger a_0a_1^\dagger a_1)$, together with $\tilde G=\exp(-\tfrac{i\pi}4(a_0-a_0^\dagger)(a_1+a_1^\dagger))$ of (14); (b) the set (15), $\exp(\tfrac{i\pi}4a_0^\dagger a_0)$, $\exp(\tfrac{i\pi}4(a_0^\dagger a_1+a_1^\dagger a_0))$, $\exp(\tfrac{i\pi}4(a_1a_0+a_0^\dagger a_1^\dagger))$, $\exp(i\pi a_0^\dagger a_0a_1^\dagger a_1)$.
--
--   Differences from the source:
--   - reading: 'universal set' (pp. 4-8) → IsUniversalParity: every parity-preserving unitary on m LFMs, every ε > 0: some circuit of gate applications on m + a modes, ancillas |0⟩ padded on the right and returned to |0⟩, approximates U up to a global phase e^{iθ} within ε‖ξ‖ for all ξ; reason: the paper's notion (p. 4: 'to any given precision, using ancillas'; p. 5: gates up to overall phase factors; only parity-preserving operators are physical)
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 4, Eq. (15) (p. 8)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 4, Eq. (15) (p. 8).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 4, Eq. (15)** (p. 8; goal). The fermionic gates (13) together with `G̃` of (14), and the four gates
`exp(iπ/4 a_0†a_0)`, `exp(iπ/4 (a_0†a_1 + a_1†a_0))`, `exp(iπ/4 (a_1a_0 + a_0†a_1†))`, `exp(iπ a_0†a_0a_1†a_1)` of (15),
applied to LFMs, are each universal for parity-preserving unitaries (any precision, ancilla LFMs in `|0⟩`
returned to `|0⟩`, up to an overall phase). -/
theorem fermionic_universal_eq15 :
    IsUniversalParity (lfmApps gates13_14) ∧ IsUniversalParity (lfmApps gates15) := by sorry

end FermionicQC
