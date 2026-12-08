-- Prove2me | Theorems.hex_ad.hex_2c.Thm_AntisymEnt_lemma_6
-- name    : AntisymEnt.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:08.505425+00:00
-- url     : https://prove2.me/theorems/ad2ce444-b635-50ff-9bee-4819ef53fc1d
-- title:
--   Lemma 6 — $E_{sq}(\alpha_d)\le\log_2\frac{d+2}{d}$ for even $d$ and $\le\frac12\log_2\frac{d+3}{d-1}$ for odd $d$
-- statement:
--   For every even $d\ge2$,
--   $$E_{sq}(\alpha_d)\le\log_2\frac{d+2}{d},$$
--   and for every odd $d\ge3$,
--   $$E_{sq}(\alpha_d)\le\frac12\log_2\frac{d+3}{d-1},$$
--   with $E_{sq}$ the squashed entanglement of Eq. (4) in bits.
--
--   Differences from the source:
--   - encoding: even d, odd d → even d ≥ 2, odd d ≥ 3; reason: α_d is defined exactly for d ≥ 2; this only excludes undefined cases
--   - encoding: real-valued measures, possibly +∞ → values in [0, ∞] (ℝ≥0∞); real bounds enter through ENNReal.ofReal; reason: every real bound compared is nonnegative, so ofReal changes no value
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 6, p. 7

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 6** (arXiv:0910.4151v5, p. 7). For even `d ≥ 2`, `E_sq(α_d) ≤ log₂((d+2)/d)`; for odd
`d ≥ 3`, `E_sq(α_d) ≤ ½ log₂((d+3)/(d−1))`. -/
theorem lemma_6 :
    (∀ d : ℕ, 2 ≤ d → Even d →
      squashedEnt (alphaState d) ≤ ENNReal.ofReal (Real.logb 2 (((d : ℝ) + 2) / d))) ∧
    (∀ d : ℕ, 3 ≤ d → Odd d →
      squashedEnt (alphaState d) ≤
        ENNReal.ofReal (1 / 2 * Real.logb 2 (((d : ℝ) + 3) / ((d : ℝ) - 1)))) := by sorry

end AntisymEnt
