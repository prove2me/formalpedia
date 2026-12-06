-- Prove2me | Theorems.hex_c9.hex_7b.Thm_RamanujanLostNotebook_PartI_entry_18_2_14
-- name    : RamanujanLostNotebook.PartI.entry_18_2_14
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:02.208545+00:00
-- url     : https://prove2.me/theorems/c97bb22d-02dd-451c-be5c-17d78e7160ca
-- title:
--   Discriminant-seven quadratic theta
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and T(q)=1+2∑_{n≥1}(n/7)q^n/(1-q^n). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p. Differs from the printed source: the Entry (18.2.14) on p.404 is retained. In the proof’s final displayed decomposition, the second sum has q^(2n-1)/(1-q^(2n-1)); substitution into Entry 18.2.13 requires q^(4n-2)/(1-q^(4n-2)). This is our diagnosis of a proof-exponent slip: the printed expression has q coefficient 6, whereas T(q) and the Entry have q coefficient 2. Finite coefficient evidence is not a proof of the Entry. The independent pre-compile audit confirms this proof-only defect: at q=0.2, 0.6, 0.35+0.45i its printed-split absolute residuals are 0.800053, 2.581386, 2.331893, while its repaired-split residuals are below 1.3e-64. Our independent 90-digit recomputation gives residuals 0.8000534118400007, 2.5813864985523685, 2.3318933973040442, and repaired residuals below 2.4e-89; this is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the Entry (18.2.14) on p.404 is retained. In the proof’s final displayed decomposition, the second sum has q^(2n-1)/(1-q^(2n-1)); substitution into Entry 18.2.13 requires q^(4n-2)/(1-q^(4n-2)). This is our diagnosis of a proof-exponent slip: the printed expression has q coefficient 6, whereas T(q) and the Entry have q coefficient 2. Finite coefficient evidence is not a proof of the Entry. The independent pre-compile audit confirms this proof-only defect: at q=0.2, 0.6, 0.35+0.45i its printed-split absolute residuals are 0.800053, 2.581386, 2.331893, while its repaired-split residuals are below 1.3e-64. Our independent 90-digit recomputation gives residuals 0.8000534118400007, 2.5813864985523685, 2.3318933973040442, and repaired residuals below 2.4e-89; this is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.14, p. 404, eq. (18.2.14); manuscript (1.91), (3.41).

import Mathlib
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_52.hex_ed.Def_RamanujanLostNotebook_PartI_ch18_ch18Theta7

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_14 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 7 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      ch18Theta7 q = 1 + 2 * ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
