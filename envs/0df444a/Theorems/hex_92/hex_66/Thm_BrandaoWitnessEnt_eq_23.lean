-- Prove2me | Theorems.hex_92.hex_66.Thm_BrandaoWitnessEnt_eq_23
-- name    : BrandaoWitnessEnt.eq_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:33.547486+00:00
-- url     : https://prove2.me/theorems/92665f55-15a7-55db-a8f6-99de36eacd10
-- title:
--   Eq. (23) — $E^s\le E^r$ for levels $s\ge r$, and $E^1$ bounds every coarser split
-- statement:
--   Fix a $k$-partite split and a set $C$; $E^r_C$ is the witnessed entanglement over $r$-witnesses in $C$.
--
--   (a) For levels $1\le r\le s$ with $\mathcal W_r\cap C$ compact and every density operator $\rho$: $E^s_C(\rho)\le E^r_C(\rho)$.
--
--   (b) Suppose $\mathcal W_1\cap C$ is compact. Group the parties into coarser parties, party $l$ joining group $g(l)$. A witness of the coarser split is a Hermitian $W$ with $\operatorname{Re}\langle\psi|W|\psi\rangle\ge0$ for every product $\psi$ across the groups. For every density operator $\rho$, the witnessed entanglement over these witnesses in $C$ is at most $E^1_C(\rho)$.
--
--   Differences from the source:
--   - reading: E_m (witnesses detecting m-partite entanglement), E_m ≥ E_n for n ≥ m → witnessedEnt r C over the r-witnesses of Eq. (3) (positive on r-separable states), r ≤ s; reason: E_1 is the fully separable one, as the paper says; Eq. (3) defines the witness of each level
--   - reading: "other splits formed by grouping several original parties into one" → a labelling g of the parties by groups; witnesses positive on products across the groups, on the same Hilbert space; reason: the coarser split's Hilbert space is the original one regrouped; its separable product vectors are the products across the groups
--   - reading: the paper's standing assumption that M is compact (p. 3, footnote [31]) → hypothesis IsCompact (W_r ∩ C) (W_1 ∩ C in (b)); reason: needed for the infimum to be finite; for the sets the paper uses it holds
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (23), p. 5

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (23)** (p. 5). Fix a `k`-partite split and a set `C`. (a) For separability levels
`1 ≤ r ≤ s` with `W_r ∩ C` compact, `E^s_C(ρ) ≤ E^r_C(ρ)` for every density operator `ρ`.
(b) If `W_1 ∩ C` is compact, then for every grouping `g` of the parties into coarser parties
(party `l` joins group `g l`), the witnessed entanglement of the coarser split (witnesses for the
products across the groups) is at most `E^1_C(ρ)`. -/
theorem eq_23 {k : ℕ} (d : Fin k → ℕ) (C : Set (Op d)) :
    (∀ r s : ℕ, 1 ≤ r → r ≤ s → IsCompact ({W : Op d | IsRWitness r W} ∩ C) →
      ∀ ρ : Op d, IsDensity ρ → witnessedEnt s C ρ ≤ witnessedEnt r C ρ) ∧
    (∀ (β : Type) [Fintype β] (g : Fin k → β),
      IsCompact ({W : Op d | IsRWitness 1 W} ∩ C) →
      ∀ ρ : Op d, IsDensity ρ →
        witnessedEntOf ({W : Op d | IsPartWitness g W} ∩ C) ρ ≤ witnessedEnt 1 C ρ) := by sorry

end BrandaoWitnessEnt
