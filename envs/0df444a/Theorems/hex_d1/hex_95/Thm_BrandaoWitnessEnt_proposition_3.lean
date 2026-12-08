-- Prove2me | Theorems.hex_d1.hex_95.Thm_BrandaoWitnessEnt_proposition_3
-- name    : BrandaoWitnessEnt.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:38.757856+00:00
-- url     : https://prove2.me/theorems/d195cbea-ed83-56a8-9806-02a8ada2d72b
-- title:
--   Proposition 3 — $E^{ij}_{n:m}(\rho)\le E^1_{n:m}(\rho)$, also for $E^{PPT}_{n:m}$
-- statement:
--   Let $\rho$ be a density operator of $k$ parties, $i\ne j$ two parties and $n,m\ge0$. Let $E^{ij}_{n:m}(\rho)$ be the localizable entanglement: the supremum over separable instruments of $\sum_lp_lE_{n:m}(\operatorname{Tr}_{/ij}\rho'_l)$, with $E_{n:m}$ the bipartite quantity of the split $i:j$. Then
--   $$E^{ij}_{n:m}(\rho)\le E^1_{n:m}(\rho),$$
--   where $E^1_{n:m}$ uses the witnesses of full separability of the $k$ parties. The same holds with $E^{PPT}_{n:m}$ on both sides.
--
--   Differences from the source:
--   - generalization: the maximum over LOCC protocols in (24) → the supremum over separable instruments (product Kraus operators, any output dimensions); reason: separable instruments contain LOCC, so this E^{ij} is at least the paper's and the upper bound implies (25)
--   - reading: ∀ i, j → i ≠ j; reason: E^{ij} is the entanglement between two distinct parties i and j
--   - reading: "Note that proposition (5) also applies to E^{PPT}_{n:m}" (end of proof) → second clause with E^{PPT}_{n:m} on both sides; reason: the paper's cross-references are shifted; the remark concerns Proposition 3 itself
--   - encoding: max_µ → sSup; reason: the value set is nonempty and bounded above by n
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Proposition 3, p. 5

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_b5.hex_8c.Def_BrandaoWitnessEnt_Localizable

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Proposition 3** (p. 5, Eq. (25)). For every `k`-party density operator `ρ`, every pair of
parties `i ≠ j` and every `n, m ≥ 0`: the localizable entanglement `E^{ij}_{n:m}(ρ)` (the best
average bipartite `E_{n:m}` of the reduced `(i, j)` states over separable instruments) is at most
`E^1_{n:m}(ρ)`; and the same with `E^{PPT}_{n:m}` on both sides. -/
theorem proposition_3 {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) (n m : ℝ)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (ρ : Op d) (hρ : IsDensity ρ) :
    localizableEnt d i j n m ρ ≤ Enm 1 n m ρ ∧
    localizableEntPPT d i j n m ρ ≤ EPPTnm 1 n m ρ := by sorry

end BrandaoWitnessEnt
