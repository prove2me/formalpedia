-- Prove2me | Theorems.hex_d2.hex_83.Thm_FermionicQC_eq_24_25
-- name    : FermionicQC.eq_24_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:35.184455+00:00
-- url     : https://prove2.me/theorems/d283304b-16fb-53b6-83b6-7a66a27982b3
-- title:
--   Sec. 6, Eqs. (24)-(25) (p. 11) — Eqs. (24)-(25): Majorana operators and their anticommutation relations
-- statement:
--   For $m$ LFMs and $k<m$: $c_{2k}=a_k+a_k^\dagger=\sigma^x[k]\prod_{j<k}\sigma^z[j]$ and $c_{2k+1}=(a_k-a_k^\dagger)/i=\sigma^y[k]\prod_{j<k}\sigma^z[j]$ (24); the $c_j$ are Hermitian and $c_jc_k+c_kc_j=2\delta_{jk}$ (25).
--
--   Differences from the source: none.
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 6, Eqs. (24)-(25) (p. 11)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 6, Eqs. (24)-(25) (p. 11).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 6, Eqs. (24)-(25)** (p. 11). The Hermitian operators `c_{2k} = a_k + a_k† = σ^x[k] ∏_{j<k} σ^z[j]` and
`c_{2k+1} = (a_k - a_k†)/i = σ^y[k] ∏_{j<k} σ^z[j]` (24) satisfy `c_j c_k + c_k c_j = 2 δ_jk` (25). -/
theorem eq_24_25 (m : ℕ) :
    (∀ k : Fin m, cAt m (2 * k.val) = annihilate m k + create m k ∧
      cAt m (2 * k.val) = pauliString (fun j : Fin m => if j < k then pauliZ else if j = k then pauliX else 1) ∧
      cAt m (2 * k.val + 1) = (-Complex.I) • (annihilate m k - create m k) ∧
      cAt m (2 * k.val + 1) = pauliString (fun j : Fin m => if j < k then pauliZ else if j = k then pauliY else 1)) ∧
    (∀ i : Fin (2 * m), (majorana m i)ᴴ = majorana m i) ∧
    ∀ i j : Fin (2 * m), majorana m i * majorana m j + majorana m j * majorana m i = if i = j then 2 else 0 := by sorry

end FermionicQC
