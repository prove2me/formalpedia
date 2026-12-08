-- Prove2me | Theorems.hex_4b.hex_9c.Thm_ModiDiscord_eq_65
-- name    : ModiDiscord.eq_65
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:57.193956+00:00
-- url     : https://prove2.me/theorems/4b9cfde8-eae9-5171-9387-ee462f98b5da
-- title:
--   Sec. III.D.5, Eq. (65) — $D(B|A)=E_F(B:C)-S(B|A)$ for a purification $C$ of $\rho_{AB}$
-- statement:
--   For every pure state $|\psi_{ABC}\rangle$ of finite-dimensional systems (so $C$ purifies $\rho_{AB}$; $C$ of any dimension), $D(B|A)=E_F(B:C)-S(B|A)$ with $S(B|A)=S(AB)-S(A)$.
--
--   Differences from the source: none.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.D.5, Eq. (65), p. 20

import Definitions.hex_b3.hex_93.Def_ModiDiscord_Tripartite

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Discord from the entanglement of formation, Eq. (65)** (Modi et al., arXiv:1112.6238v3,
Sec. III.D.5, p. 20). For every pure state `|ψ_ABC⟩` (so that `C` purifies `ρ_AB`; any finite
dimension of `C`), `D(B|A) = E_F(B:C) − S(B|A)` with `S(B|A) = S(AB) − S(A)`. -/
theorem eq_65 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (ψ : EuclideanSpace ℂ ((A × B) × C)) (hψ : ‖ψ‖ = 1) :
    discord (rhoAB ψ) = MadhokDiscord.EoF (rhoBC ψ) - condEntropy (rhoAB ψ) := by sorry

end ModiDiscord
