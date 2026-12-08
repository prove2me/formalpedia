-- Prove2me | Theorems.hex_d1.hex_68.Thm_FermionicQC_eq_20
-- name    : FermionicQC.eq_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:02.120517+00:00
-- url     : https://prove2.me/theorems/d1683b27-1c9b-5cd4-a559-35c344c87498
-- title:
--   Sec. 5, Eq. (20) (p. 10) — Eq. (20): inverse of the encoding, nⱼ = xⱼ − Σ_{s∈K(j)} xₛ, |K(j)| ≤ ⌈log₂ m⌉
-- statement:
--   For every $n$ and $j<m$, with $x=J(n)$ of (19): $n_j=x_j-\sum_{s\in K(j)}x_s\pmod 2$, and $K(j)$ (Eq. (20)) has at most $\lceil\log_2m\rceil$ elements.
--
--   Differences from the source:
--   - generalization: the sum in (20) contains only O(log m) terms → |K(j)| ≤ ⌈log₂ m⌉; reason: an explicit bound implies O(log m)
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 5, Eq. (20) (p. 10)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 5, Eq. (20) (p. 10).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 5, Eq. (20)** (p. 10; `O(log m)` made explicit). The inverse of the encoding (19):
`n_j = x_j - ∑_{s ∈ K(j)} x_s (mod 2)`, and `K(j)` has at most `⌈log₂ m⌉` elements. -/
theorem eq_20 (m : ℕ) (n : Qubits m) (j : Fin m) :
    n j = bkCode m n j - ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val ∈ bkK j.val), bkCode m n s ∧
    (bkK j.val).ncard ≤ Nat.clog 2 m := by sorry

end FermionicQC
