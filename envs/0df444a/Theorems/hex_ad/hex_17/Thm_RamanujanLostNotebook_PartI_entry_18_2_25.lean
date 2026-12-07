-- Prove2me | Theorems.hex_ad.hex_17.Thm_RamanujanLostNotebook_PartI_entry_18_2_25
-- name    : RamanujanLostNotebook.PartI.entry_18_2_25
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:32.722803+00:00
-- url     : https://prove2.me/theorems/ad17c41e-f060-4f7b-9ff3-5abb50e28a85
-- title:
--   Squared discriminant-three theta product
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and φ(q)^2φ(q³)^2=1+4∑_{n≥1}χ₀,₃(n)nq^n/(1-(-q)^n). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p. Differs from the printed source: the Entry formula on p.407 is retained, but its proof has q^(6n+6) where q^(6n+4) is required (twice). These are our diagnoses of the proof text, not changes to the Entry. The corrected residue decomposition agrees numerically; numerical evidence, not a proof. The independent pre-compile audit confirms only these two bad exponents: at q=0.2, 0.6, 0.35+0.45i its printed-split absolute residuals are 0.0246193, 1.692787, 1.857273, while its repaired residuals are below 1.2e-66. Our independent 90-digit recomputation gives residuals 0.02461931717847589, 1.6927874502922756, 1.8572728364154234, and two-exponent-repair residuals below 6e-90; the printed multiplier is already 6n+5. The quoted printed-split residuals were measured on 1 + 4·(split), i.e. 4 times the residual of the printed sum equation. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the Entry formula on p.407 is retained, but its proof has q^(6n+6) where q^(6n+4) is required (twice). These are our diagnoses of the proof text, not changes to the Entry. The corrected residue decomposition agrees numerically; numerical evidence, not a proof. The independent pre-compile audit confirms only these two bad exponents: at q=0.2, 0.6, 0.35+0.45i its printed-split absolute residuals are 0.0246193, 1.692787, 1.857273, while its repaired residuals are below 1.2e-66. Our independent 90-digit recomputation gives residuals 0.02461931717847589, 1.6927874502922756, 1.8572728364154234, and two-exponent-repair residuals below 6e-90; the printed multiplier is already 6n+5. The quoted printed-split residuals were measured on 1 + 4·(split), i.e. 4 times the residual of the printed sum equation. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.25, p. 407, eq. (1.62).

import Mathlib
import Definitions.hex_4e.hex_e4.Def_RamanujanLostNotebook_PartI_ch18_ch18Principal
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_25 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n =>
      (ch18Principal 3 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) /
        (1 - (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi q ^ 2 * thetaPhi (q ^ 3) ^ 2 = 1 + 4 * ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
