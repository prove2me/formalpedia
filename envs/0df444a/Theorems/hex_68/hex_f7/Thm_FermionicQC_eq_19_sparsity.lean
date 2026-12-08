-- Prove2me | Theorems.hex_68.hex_f7.Thm_FermionicQC_eq_19_sparsity
-- name    : FermionicQC.eq_19_sparsity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:02.285826+00:00
-- url     : https://prove2.me/theorems/68f775fe-c9f6-597f-8a4f-5d83a9fbe6de
-- title:
--   Sec. 5, Eq. (19) sparsity (p. 10) — Eq. (19) sparsity: each nₛ enters at most ⌈log₂ m⌉+1 of the xⱼ
-- statement:
--   In the encoding (19), $x_j=\sum_{s\preceq j}n_s$, each $n_s$ enters at most $\lceil\log_2m\rceil+1$ of the $x_j$ ($j<m$), and $J\sigma^x[s]J^\dagger=\prod_{j<m,\ s\preceq j}\sigma^x[j]$: applying $\sigma^x$ to a logical qubit is at most $\lceil\log_2m\rceil+1$ $\sigma^x$ gates on code qubits.
--
--   Differences from the source:
--   - generalization: each n_s enters only O(log m) of the x_j → card {j < m | s ⪯ j} ≤ ⌈log₂ m⌉ + 1 (Nat.clog 2 m + 1); reason: an explicit bound implies the O(log m) claim; the j ⪰ s below m are s OR (2^l − 1)
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 5, Eq. (19) sparsity (p. 10)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 5, Eq. (19) sparsity (p. 10).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 5, Eq. (19) sparsity** (p. 10; `O(log m)` made explicit). In the encoding (19), each `n_s` enters at most
`⌈log₂ m⌉ + 1` of the `x_j` (`j < m`), and `J σ^x[s] J† = ∏_{j < m, s ⪯ j} σ^x[j]`. -/
theorem eq_19_sparsity (m : ℕ) (s : Fin m) :
    (Finset.univ.filter (fun j : Fin m => bkLE s.val j.val)).card ≤ Nat.clog 2 m + 1 ∧
    bkEncode m * qubitApply (op1 pauliX) ![s] * (bkEncode m)ᴴ =
      pauliString (fun j : Fin m => if bkLE s.val j.val then pauliX else 1) := by sorry

end FermionicQC
