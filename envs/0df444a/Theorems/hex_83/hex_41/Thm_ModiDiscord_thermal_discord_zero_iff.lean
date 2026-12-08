-- Prove2me | Theorems.hex_83.hex_41.Thm_ModiDiscord_thermal_discord_zero_iff
-- name    : ModiDiscord.thermal_discord_zero_iff
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:29:32.039596+00:00
-- url     : https://prove2.me/theorems/83412d0b-0163-53cf-98c0-8a1c9989ea44
-- title:
--   Sec. IV.A.2 — $D(B|A)=0$ iff the projective thermal discord $\tilde D_{\rm th}(B|A)=0$
-- statement:
--   For every finite-dimensional state $\rho_{AB}$, $D(B|A)=0$ if and only if $\tilde D_{\rm th}(B|A)=0$, where $\tilde D_{\rm th}(B|A)=\min_{\{\Pi_a\}}[S(A')+S(B|\{\Pi_a\})]-S(AB)$ over rank-one projective measurements of $A$ (Eq. (8)).
--
--   Differences from the source: none.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. IV.A.2, p. 25

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Same null set for thermal discord** (Modi et al., arXiv:1112.6238v3, Sec. IV.A.2, p. 25). For
every finite-dimensional state `ρ_AB`, `D(B|A) = 0` iff `D̃_th(B|A) = 0`, where `D̃_th` is the
projective thermal discord of Eq. (8). -/
theorem thermal_discord_zero_iff {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    discord ρ = 0 ↔ thermalDiscord ρ = 0 := by sorry

end ModiDiscord
