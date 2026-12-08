-- Prove2me | Theorems.hex_c5.hex_3c.Thm_FermiTrotter_corollary_1
-- name    : FermiTrotter.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:42.260725+00:00
-- url     : https://prove2.me/theorems/c53ce5d0-25c5-528f-9ba2-e19f431af6e2
-- title:
--   Corollary 1 — $|\langle c_1|P|c_2\rangle|\in\{0,1\}$ and $\sum_{c_1\in S}|\langle c_1|P|c_2\rangle|\le\|P|c_2\rangle\|$
-- statement:
--   For every fermionic path $P$ and configurations $c_1,c_2$, $|\langle c_1|P|c_2\rangle|$ is $0$ or $1$; and for every set $S$ of configurations $\sum_{c_1\in S}|\langle c_1|P|c_2\rangle|\le\|P|c_2\rangle\|$.
--
--   Differences from the source:
--   - encoding: "any set S of configurations" → a Finset of configurations; reason: there are finitely many configurations, so every set is finite
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Corollary 1 (p. 29)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_ed.hex_23.Def_FermiTrotter_Paths

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Corollary 1** (p. 29). For every fermionic path `P` and configurations `c₁`, `c₂`,
`|⟨c₁|P|c₂⟩|` is either `0` or `1`; furthermore `Σ_{c₁ ∈ S} |⟨c₁|P|c₂⟩| ≤ ‖P|c₂⟩‖` for any
set `S` of configurations. -/
theorem corollary_1 (n : ℕ) (P : Path n) (c₁ c₂ : RealTsirelson.Fock n)
    (S : Finset (RealTsirelson.Fock n)) :
    (‖⟪basisVec c₁, act P.eval (basisVec c₂)⟫_ℂ‖ = 0 ∨
      ‖⟪basisVec c₁, act P.eval (basisVec c₂)⟫_ℂ‖ = 1) ∧
    ∑ c ∈ S, ‖⟪basisVec c, act P.eval (basisVec c₂)⟫_ℂ‖ ≤ ‖act P.eval (basisVec c₂)‖ := by sorry

end FermiTrotter
