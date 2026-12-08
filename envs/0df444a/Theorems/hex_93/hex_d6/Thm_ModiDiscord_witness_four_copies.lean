-- Prove2me | Theorems.hex_93.hex_d6.Thm_ModiDiscord_witness_four_copies
-- name    : ModiDiscord.witness_four_copies
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:00.62273+00:00
-- url     : https://prove2.me/theorems/93d603e2-9e08-59da-8c81-2aacf8e23aec
-- title:
--   Sec. IV.D.3, Eqs. (83)-(86) — four-copy witness: $\mathrm{tr}(W\rho^{\otimes4})=\frac12\sum\mathrm{tr}([\rho_{A|\mu},\rho_{A|\nu}]^2)$; $D(B|A)=0$ iff it vanishes
-- statement:
--   For every finite-dimensional state $\rho_{AB}$, with $W=\frac12(X_A+X_A^\dagger)\otimes(V_B^{13}V_B^{24}-V_B^{12}V_B^{34})$ (Eq. (83)) acting on four copies and $\rho_{A|\mu}=\mathrm{tr}_B(\rho_{AB}G_\mu)$ for the observables $G_\mu$ of Eq. (85):
--   $$\mathrm{tr}(W\rho_{AB}^{\otimes4})=\tfrac12\sum_{\mu,\nu}\mathrm{tr}\big([\rho_{A|\mu},\rho_{A|\nu}]^2\big)\quad(86);$$
--   the $\rho_{A|\mu}$ all commute iff $D(B|A)=0$; and $D(B|A)=0$ iff $\mathrm{tr}(W\rho_{AB}^{\otimes4})=0$ (84).
--
--   Differences from the source:
--   - encoding: ρ_AB^{⊗4} on (A⊗B)^{⊗4}, W on A^{⊗4}⊗B^{⊗4}, copies 1-4 → MadhokDiscord.tensorPow ρ 4 on (Fin 4 → A) × (Fin 4 → B), copies 0-3; reason: the reindexing (A⊗B)^{⊗4} ≅ A^{⊗4}⊗B^{⊗4}; same operator
--   - encoding: d_B² observables G_m, G⁺_mn, G⁻_mn → gBasis indexed by B × B using a linear order on the labels of B: (m,m) ↦ G_m, (m,n) with m < n ↦ G⁺_mn, (n,m) ↦ G⁻_mn; reason: a labelling of the same set of observables; every finite set of labels has a linear order
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. IV.D.3, Eqs. (83)-(86), p. 29

import Definitions.hex_ff.hex_1c.Def_ModiDiscord_Witness

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **The four-copy discord witness** (Modi et al., arXiv:1112.6238v3, Sec. IV.D.3,
Eqs. (83)-(86), p. 29). For every finite-dimensional state `ρ_AB`, with
`W = ½ (X_A + X_A†) ⊗ (V_B^{13} V_B^{24} − V_B^{12} V_B^{34})` acting on four copies and
`ρ_{A|μ} = tr_B(ρ_AB G_μ)` for the observables `G_μ` of Eq. (85):
`tr(W ρ_AB^{⊗4}) = ½ Σ_{μ,ν} tr([ρ_{A|μ}, ρ_{A|ν}]²)` (86); the `ρ_{A|μ}` all commute iff
`D(B|A) = 0`; and `D(B|A) = 0` iff `tr(W ρ_AB^{⊗4}) = 0` (84). -/
theorem witness_four_copies {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [LinearOrder B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    Matrix.trace (witnessW * MadhokDiscord.tensorPow ρ 4) =
        (1 / 2 : ℂ) * ∑ μ : B × B, ∑ ν : B × B,
          Matrix.trace ((condOpA ρ μ * condOpA ρ ν - condOpA ρ ν * condOpA ρ μ) ^ 2) ∧
    ((∀ μ ν : B × B, Commute (condOpA ρ μ) (condOpA ρ ν)) ↔ discord ρ = 0) ∧
    (discord ρ = 0 ↔ Matrix.trace (witnessW * MadhokDiscord.tensorPow ρ 4) = 0) := by sorry

end ModiDiscord
