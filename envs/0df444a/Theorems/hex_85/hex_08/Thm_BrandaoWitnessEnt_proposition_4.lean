-- Prove2me | Theorems.hex_85.hex_08.Thm_BrandaoWitnessEnt_proposition_4
-- name    : BrandaoWitnessEnt.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:57.83234+00:00
-- url     : https://prove2.me/theorems/850820a0-ab68-5d30-86c3-d4ced9dc7f07
-- title:
--   Proposition 4 — $N(\rho)\le E^{PPT}_{\infty:1}(\rho)\le d\,N(\rho)$
-- statement:
--   Let $\rho$ be a density operator on $\mathbb C^d\otimes\mathbb C^d$, let $N(\rho)$ be its negativity (the sum of the absolute values of the negative eigenvalues of $\rho^{T_A}$), and let $E^{PPT}_{\infty:1}(\rho)=R^{PPT}_G(\rho)=\max\{0,-\inf\operatorname{Re}\operatorname{Tr}(W\rho)\}$ over the decomposable witnesses $W=P+Q^{T_A}$ ($P,Q\succeq0$) with $W\preceq I$. Then
--   $$N(\rho)\le E^{PPT}_{\infty:1}(\rho)\le d\,N(\rho).$$
--
--   Differences from the source:
--   - encoding: min over decomposable W ⪯ I → sInf of the value set; reason: for a state the value set is bounded below, since every witness W ⪯ I has W ⪰ −(d² − 1)I; the infimum is attained
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Proposition 4, p. 6

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Proposition 4** (p. 6, Eq. (28)). For every density operator `ρ` on `ℂ^d ⊗ ℂ^d`:
`N(ρ) ≤ E^{PPT}_{∞:1}(ρ) ≤ d·N(ρ)`, where `N` is the negativity and `E^{PPT}_{∞:1} = R^{PPT}_G`
the witnessed entanglement over decomposable witnesses `W ⪯ I`. -/
theorem proposition_4 (d : ℕ) (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hρ : IsDensity ρ) :
    bipNegativity ρ ≤ bipEPPTinf1 ρ ∧ bipEPPTinf1 ρ ≤ d * bipNegativity ρ := by sorry

end BrandaoWitnessEnt
