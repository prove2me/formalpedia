-- Prove2me | Theorems.hex_7f.hex_f5.Thm_FermionicQC_sec7_identities
-- name    : FermionicQC.sec7_identities
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:49.796936+00:00
-- url     : https://prove2.me/theorems/7ff5dc8f-3847-5978-a840-e229e0e06c9b
-- title:
--   Sec. 7, operations 1-2 (p. 12) — Sec. 7, operations 1-2: R c₀ R† = −c₁, R c₁ R† = c₀, c₂ₖc₂ₖ₊₁ = i(1 − 2a†ₖaₖ)
-- statement:
--   On $m\ge1$ LFMs, $R=\exp(\tfrac\pi4c_0c_1)$ satisfies $Rc_0R^\dagger=-c_1$ and $Rc_1R^\dagger=c_0$, and $c_{2k}c_{2k+1}=i(1-2a_k^\dagger a_k)$ for every $k<m$.
--
--   Differences from the source:
--   - encoding: R acts on Majorana fermions 0, 1 → 1 ≤ m; reason: c_0, c_1 exist only for m ≥ 1; excludes no defined case
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 7, operations 1-2 (p. 12)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 7, operations 1-2 (p. 12).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 7, operations 1-2** (p. 12). `R = exp(π/4 c_0c_1)` satisfies `R c_0 R† = -c_1`, `R c_1 R† = c_0`, and
`c_{2k} c_{2k+1} = i(1 - 2a_k†a_k)` for every LFM `k`. -/
theorem sec7_identities (m : ℕ) (hm : 1 ≤ m) :
    NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • (cAt m 0 * cAt m 1)) * cAt m 0 *
        (NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • (cAt m 0 * cAt m 1)))ᴴ = -cAt m 1 ∧
    NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • (cAt m 0 * cAt m 1)) * cAt m 1 *
        (NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • (cAt m 0 * cAt m 1)))ᴴ = cAt m 0 ∧
    ∀ k : Fin m, cAt m (2 * k.val) * cAt m (2 * k.val + 1) =
      Complex.I • (1 - (2 : ℂ) • (create m k * annihilate m k)) := by sorry

end FermionicQC
