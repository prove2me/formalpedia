-- Prove2me | Theorems.hex_9b.hex_5f.Thm_AntisymEnt_corollary_10
-- name    : AntisymEnt.corollary_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:41.033684+00:00
-- url     : https://prove2.me/theorems/9b5f978c-ec65-532e-a00c-bfc43dbc7c9b
-- title:
--   Corollary 10 (Yura) — $E_F(\alpha_3^{\otimes n})=n$ for all $n$, hence $E_C(\alpha_3)=1$
-- statement:
--   For every $n$, $E_F(\alpha_3^{\otimes n})=n$ (across $A^n:B^n$), hence $E_C(\alpha_3)=1$: both the $\liminf$ and the $\limsup$ versions of the entanglement cost (2) equal $1$, so the limit in $n$ exists and equals $1$.
--
--   Differences from the source:
--   - reading: E_C(α₃) = 1 with lim_{n→∞} in Eq. (2) → E_C⁻(α₃) = 1 and E_C⁺(α₃) = 1 (liminf and limsup in n); reason: together these say that the n-limit exists and equals 1, the full content of the equality
--   - encoding: lim_{ε→0} in Eq. (2) → supremum over ε > 0; reason: the inner quantity is non-increasing in ε, so the limit is this supremum
--   - reading: LOCC maps implemented by "a multi-round protocol" of local operations and classical communication (p. 1) → finite-round LOCC: compositions of one-way rounds (a local instrument for one party in Kraus form, its outcome sent, a channel for the other party depending on it) through arbitrary finite intermediate systems; reason: the paper does not fix the number of rounds; every protocol it uses has finitely many rounds, and with the ε-slack of (2)-(3) the finite-round class gives the same rates as its closure
--   - encoding: E_F as a minimum over ensembles (Eq. (7)) → infimum over finite pure-state ensembles in [0, ∞]; reason: the minimum is attained, so the infimum is the same number
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Corollary 10, p. 11

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_24.hex_97.Def_AntisymEnt_LOCC
import Definitions.hex_2c.hex_86.Def_AntisymEnt_Operational
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Corollary 10** (Yura; arXiv:0910.4151v5, p. 11). For every `n`, `E_F(α_3^{⊗n}) = n`, hence
`E_C(α_3) = 1`, in both readings of the `n`-limit of Eq. (2) (`liminf` and `limsup`), so the limit
exists and equals `1`. -/
theorem corollary_10 :
    (∀ n : ℕ, entFormation (bipPow (alphaState 3) n) = n) ∧
      entCostLower (alphaState 3) = 1 ∧ entCostUpper (alphaState 3) = 1 := by sorry

end AntisymEnt
