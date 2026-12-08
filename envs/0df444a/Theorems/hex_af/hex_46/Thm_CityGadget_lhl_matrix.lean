-- Prove2me | Theorems.hex_af.hex_46.Thm_CityGadget_lhl_matrix
-- name    : CityGadget.lhl_matrix
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:18.115564+00:00
-- url     : https://prove2.me/theorems/af46940f-5d06-5049-b820-f72a121ae061
-- title:
--   Leftover hash lemma for a binary matrix over $\mathbb{Z}_{2^k}$
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$ and $q=2^k$. Let $\bar A$ be uniform in $\mathbb{Z}_q^{n\times\bar m}$, $R$ uniform in $\{0,1\}^{\bar m\times nk}$ and $U$ uniform in $\mathbb{Z}_q^{n\times nk}$, independent. Then
--
--   $$\mathrm{SD}\big((\bar A,\ \bar AR),\ (\bar A,\ U)\big)\le nk\cdot\tfrac12\sqrt{q^n/2^{\bar m}}.$$
--
--   Here $\mathrm{SD}$ is the statistical distance $\tfrac12\sum_x|P(x)-Q(x)|$ between the two output distributions, all inputs being uniform on their finite domains.
--
--   The $nk$ columns of $\bar AR$ share the same $\bar A$, so the bound is $nk$ times the one-column bound.
--
--   **Formalization Note.** $R$ is sampled as a Boolean matrix and mapped to integers by `bitMat`.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked); O. Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, STOC 2005, https://doi.org/10.1145/1568318.1568324 (subset-sum leftover hash lemma)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **Leftover hash lemma for a binary matrix** (hybrid over the `nk` columns; cf. Micciancio–Peikert 2012, §4–5):
for uniform `Ā` and uniform `R ∈ {0,1}^{m̄ × nk}`, the pair `(Ā, Ā R)` is within
statistical distance `nk · (1/2)·√(q^n / 2^m̄)` of uniform. -/
theorem lhl_matrix (n k mbar : ℕ) :
    SD (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) (Fin n × Fin k) Bool =>
          (p.1, p.1 * castMat k (bitMat p.2)))
       (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin n) (Fin n × Fin k) (Zq k) => p)
      ≤ (n * k : ℝ) * lhlBound n k mbar := by sorry

end CityGadget
