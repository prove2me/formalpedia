-- Prove2me | Theorems.hex_c4.hex_f0.Thm_ModiDiscord_cp_classical_initial
-- name    : ModiDiscord.cp_classical_initial
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:46.390668+00:00
-- url     : https://prove2.me/theorems/c4f0b29a-1ad3-5a14-a2cb-417a1c1664ad
-- title:
--   Sec. VIII.D, Eqs. (125)-(126) — a classical-quantum initial state $\sum_sp_s\Pi_s\otimes\rho_{E|s}$ gives completely positive reduced dynamics $\mathfrak B=\sum_s\mathfrak B_s\Pi_s$
-- statement:
--   Let $\{\Pi_s\}$ be the rank-one projectors of an orthonormal basis of $S$, $\rho_{E|s}$ states of $E$, and $U$ a unitary on $S\otimes E$. The map $\mathfrak B(X)=\sum_s\mathfrak B_s(\Pi_sX\Pi_s)$, $\mathfrak B_s(Y)=\mathrm{tr}_E(U(Y\otimes\rho_{E|s})U^\dagger)$, is completely positive and trace preserving, and for every probability vector $p$ it gives the reduced dynamics of $\rho_{SE}=\sum_sp_s\Pi_s\otimes\rho_{E|s}$: $\mathfrak B(\sum_sp_s\Pi_s)=\mathrm{tr}_E(U\rho_{SE}U^\dagger)$.
--
--   Differences from the source:
--   - reading: B = Σ_s B_s Π_s → X ↦ Σ_s B_s(Π_s X Π_s); reason: Π_s acts as the pinching Π_s · Π_s, the only reading under which B is a map on all inputs (footnote 5)
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. VIII.D, Eqs. (125)-(126), p. 49

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Classical initial correlations give completely positive dynamics, Eqs. (125)-(126)** (Modi et
al., arXiv:1112.6238v3, Sec. VIII.D, p. 49). Let `ρ_SE = Σ_s p_s Π_s ⊗ ρ_{E|s}` with `{Π_s}`
orthonormal rank-one projectors of `S`, and `U` a unitary on `S ⊗ E`. The map
`𝔅(X) = Σ_s 𝔅_s(Π_s X Π_s)`, `𝔅_s(Y) = tr_E(U (Y ⊗ ρ_{E|s}) U†)`, is completely positive and trace
preserving, and on every `ρ_S = Σ_s p_s Π_s` it gives the reduced dynamics
`𝔅(ρ_S) = tr_E(U ρ_SE U†)`. -/
theorem cp_classical_initial {S E : Type} [Fintype S] [DecidableEq S] [Fintype E]
    [DecidableEq E] (e : OrthonormalBasis S ℂ (EuclideanSpace ℂ S)) (ρE : S → Matrix E E ℂ)
    (hρE : ∀ s, QAlgorithms.IsDensityMatrix (ρE s)) (U : Matrix (S × E) (S × E) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (S × E) ℂ) :
    QAlgorithms.IsChannel (fun X : Matrix S S ℂ => ∑ s, QAlgorithms.traceRight
        (U * ((basisProj e s * X * basisProj e s) ⊗ₖ ρE s) * Uᴴ)) ∧
    ∀ p : S → ℝ, (∀ s, 0 ≤ p s) → ∑ s, p s = 1 →
      (∑ s, QAlgorithms.traceRight (U * ((basisProj e s * (∑ s', (p s' : ℂ) • basisProj e s') *
          basisProj e s) ⊗ₖ ρE s) * Uᴴ)) =
        QAlgorithms.traceRight (U * (∑ s, (p s : ℂ) • (basisProj e s ⊗ₖ ρE s)) * Uᴴ) := by sorry

end ModiDiscord
