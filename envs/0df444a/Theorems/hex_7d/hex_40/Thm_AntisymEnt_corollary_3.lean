-- Prove2me | Theorems.hex_7d.hex_40.Thm_AntisymEnt_corollary_3
-- name    : AntisymEnt.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:26.563436+00:00
-- url     : https://prove2.me/theorems/7d4062fe-10be-5f20-a4fb-3b7a54cbcab3
-- title:
--   Corollary 3 — $E^\infty_{R,\mathrm{sep}}(\alpha_d)\ge\log_2\sqrt{4/3}\approx0.2075$
-- statement:
--   For every $d\ge2$, the regularised relative entropy of entanglement of $\alpha_d$ with respect to separable states (Eq. (9)) satisfies
--   $$E^\infty_{R,\mathrm{sep}}(\alpha_d)\ge\log_2\sqrt{\tfrac43}\approx0.2075 .$$
--
--   Differences from the source:
--   - reading: D(ρ‖σ) = Tr ρ[log ρ − log σ] (p. 4) → log base 2, and D = +∞ when supp ρ ⊄ supp σ; reason: the paper's entropies and bounds are in log₂; the +∞ convention is the standard meaning of the formula off support
--   - encoding: E^∞_{R,sep} = lim_{n→∞} (1/n) E_{R,sep}(ρ^{⊗n}) (Eq. (9)) → infimum over n ≥ 1 of E_{R,sep}(ρ^{⊗n})/n; reason: n ↦ E_{R,sep}(ρ^{⊗n}) is subadditive (tensor products of separable states are separable), so by Fekete the limit exists and equals the infimum
--   - encoding: min over separable σ → infimum over separable states in [0, ∞]; reason: the same number (the separable states form a compact set)
--   - encoding: α_d for an unspecified d → d ≥ 2; reason: α_d = (2/(d(d−1)))P_∧ is defined (nonzero antisymmetric subspace) exactly for d ≥ 2; this only excludes undefined cases
--   - encoding: real-valued measures, possibly +∞ → values in [0, ∞] (ℝ≥0∞); real bounds enter through ENNReal.ofReal; reason: every real bound compared is nonnegative, so ofReal changes no value
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Corollary 3, p. 3

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Corollary 3** (arXiv:0910.4151v5, p. 3). For every `d ≥ 2`, the regularised relative entropy
of entanglement with respect to separable states satisfies `E^∞_{R,sep}(α_d) ≥ log₂ √(4/3) ≈ 0.2075`
(Eq. (9), relative entropy in bits, `+∞` off support, regularisation as the infimum over
`n ≥ 1`). -/
theorem corollary_3 (d : ℕ) (hd : 2 ≤ d) :
    ENNReal.ofReal (Real.logb 2 (Real.sqrt (4 / 3))) ≤ regRelEntSep (alphaState d) := by sorry

end AntisymEnt
