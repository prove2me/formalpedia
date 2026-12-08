-- Prove2me | Theorems.hex_86.hex_f9.Thm_CityGadget_trapdoor_uniform
-- name    : CityGadget.trapdoor_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:18.130075+00:00
-- url     : https://prove2.me/theorems/86f996e1-c2dd-5e83-a5fe-49935ff607cb
-- title:
--   A matrix generated with a G-trapdoor is statistically close to uniform
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$, $q=2^k$, and let $G=I_n\otimes(1,2,\dots,2^{k-1})\in\mathbb{Z}_q^{n\times nk}$ be the gadget matrix, with columns indexed by pairs $(i,j)$, $i<n$, $j<k$. Let $H\in\mathbb{Z}_q^{n\times n}$ be any tag, $\bar A$ uniform in $\mathbb{Z}_q^{n\times\bar m}$ and $R$ uniform in $\{0,1\}^{\bar m\times nk}$, independent. Then
--
--   $$\mathrm{SD}\big([\,\bar A\mid HG-\bar AR\,],\ \text{uniform on }\mathbb{Z}_q^{n\times(\bar m+nk)}\big)\le nk\cdot\tfrac12\sqrt{q^n/2^{\bar m}}.$$
--
--   Here $\mathrm{SD}$ is the statistical distance $\tfrac12\sum_x|P(x)-Q(x)|$ between the two output distributions, all inputs being uniform on their finite domains.
--
--   This is the statistical instantiation of trapdoor generation: the public matrix is statistically close to a uniform matrix, while $R$ is a trapdoor for it. The bound is below $1$ once $\bar m>nk+2\log_2(nk)-2$.
--
--   **Formalization Note.** $R$ is sampled as a Boolean matrix (`bitMat`); the bound is `(n * k) * lhlBound n k mbar`.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **A matrix generated with a trapdoor is statistically close to uniform** (statistical
instantiation of trapdoor generation; cf. Micciancio–Peikert 2012, §4–5): for every tag `H`, with `Ā` uniform and
`R` uniform in `{0,1}^{m̄ × nk}`, the matrix `A = [Ā | H·G − Ā·R]` is within statistical
distance `nk · (1/2)·√(q^n / 2^m̄)` of a uniform matrix in `ℤ_q^{n × (m̄ + nk)}`. -/
theorem trapdoor_uniform (n k mbar : ℕ) (H : Matrix (Fin n) (Fin n) (Zq k)) :
    SD (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) (Fin n × Fin k) Bool =>
          trapA p.1 (bitMat p.2) H)
       (fun U : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin k)) (Zq k) => U)
      ≤ (n * k : ℝ) * lhlBound n k mbar := by sorry

end CityGadget
