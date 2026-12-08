-- Prove2me | Theorems.hex_54.hex_51.Thm_MadhokDiscord_discord_le_entropy_B
-- name    : MadhokDiscord.discord_le_entropy_B
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:59.789353+00:00
-- url     : https://prove2.me/theorems/5451a7ca-f247-50b7-88be-300c7f1a4a59
-- title:
--   Upper bound — $\mathcal D(A|B)\le S(B)$, the entropy of the measured subsystem
-- statement:
--   For every bipartite density matrix $\rho_{AB}$, $\mathcal D(\rho_{AB})\le S(\rho_B)$, the von Neumann entropy of the measured subsystem $B$.
--
--   Differences from the source: none.
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Upper bound, p. 3

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

namespace MadhokDiscord

/-- **Upper bound** (Madhok, Datta, arXiv:1008.4135v2, p. 3): discord is at most the von Neumann
entropy of the measured subsystem, `D(A|B) ≤ S(B) = S(ρ_B)`. -/
theorem discord_le_entropy_B {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    discord ρ ≤ QAlgorithms.vnEntropy (QAlgorithms.traceLeft ρ) := by sorry

end MadhokDiscord
