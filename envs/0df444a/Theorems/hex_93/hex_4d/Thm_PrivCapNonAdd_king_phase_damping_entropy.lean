-- Prove2me | Theorems.hex_93.hex_4d.Thm_PrivCapNonAdd_king_phase_damping_entropy
-- name    : PrivCapNonAdd.king_phase_damping_entropy
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-13T19:36:00.735439+00:00
-- url     : https://prove2.me/theorems/934da884-79ff-591b-b566-6c24ab365f7a
-- title:
--   King's phase-damping entropy bound (King 2003, Lemma 3)
-- statement:
--   Let $q \in (0, 1)$, let $d \ge 2$ be an integer, let $\alpha$ be a finite index type, and let $\rho \in M_{d|\alpha|}(\mathbb{C})$ be a bipartite density matrix with $d \times d$ block structure $\rho_{ij} \in M_{|\alpha|}(\mathbb{C})$ ($i, j \in \{0, \dots, d-1\}$). Let $\Phi(\rho)$ be the output of the uniform phase-damping channel on the first register, defined blockwise by $(\Phi(\rho))_{ii} = \rho_{ii}$ and $(\Phi(\rho))_{ij} = (1 - q)\rho_{ij}$ for $i \ne j$. Then the von Neumann entropy (in base $2$) satisfies
--   $$H\!\left(1 - q + \frac{q}{d}, \frac{q}{d}, \dots, \frac{q}{d}\right) - \log_2 d + \sum_{i=0}^{d-1} H(\rho_{ii}) \le H(\Phi(\rho)),$$
--   where $H(1 - q + \frac{q}{d}, \frac{q}{d}, \dots, \frac{q}{d}) = \frac{1}{\ln 2}\left(\operatorname{negMulLog}\!\left(1 - q + \frac{q}{d}\right) + (d - 1)\operatorname{negMulLog}\!\left(\frac{q}{d}\right)\right)$ is the minimum output entropy of the $d$-dimensional depolarizing channel $\mathcal{D}_q$.
-- source:
--   C. King, The capacity of the quantum depolarizing channel, IEEE Trans. Inform. Theory 49 (2003), 221-229, arXiv:quant-ph/0204172, Lemma 3 (derivative at p = 1 via the logarithmic Lieb-Thirring inequality).

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic

open Matrix
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- King (2003), arXiv:quant-ph/0204172, Lemma 3 (entropy version): for a bipartite density
matrix `ρ` on `Fin d × α` (`2 ≤ d`) and `0 < q < 1`, applying the uniform phase-damping channel
that multiplies off-diagonal `Fin d`-blocks by `1 - q` satisfies
`H(1 - q + q/d, q/d, ..., q/d) - log₂ d + ∑ i, H(ρ_{ii}) ≤ H(Φ(ρ))`. -/
theorem king_phase_damping_entropy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {d : ℕ} (hd : 2 ≤ d) {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (Fin d × α) (Fin d × α) ℂ} (hρ : IsDensity ρ) :
    (Real.negMulLog (1 - q + q / d) + ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / d)) / Real.log 2 -
      Real.logb 2 d + ∑ i : Fin d, entropy (fun x y : α => ρ (i, x) (i, y)) ≤
    entropy (fun p q' : Fin d × α => (if p.1 = q'.1 then (1 : ℂ) else ((1 - q : ℝ) : ℂ)) * ρ p q') := by sorry

end PrivCapNonAdd
