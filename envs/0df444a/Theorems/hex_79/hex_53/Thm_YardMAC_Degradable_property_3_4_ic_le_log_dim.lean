-- Prove2me | Theorems.hex_79.hex_53.Thm_YardMAC_Degradable_property_3_4_ic_le_log_dim
-- name    : YardMAC.Degradable.property_3_4_ic_le_log_dim
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:38.998107+00:00
-- url     : https://prove2.me/theorems/79533e35-ef04-5301-9082-edc81dd2c48f
-- title:
--   Property (§3.4) — $I_c(\rho,\mathcal N)\le\log|A'|$
-- statement:
--   Let $\mathcal N:A'\to B$ be a channel between finite-dimensional systems, given by an isometric extension $U:A'\to BE$ ($\mathcal N=\operatorname{Tr}_EU(\cdot)U^\dagger$, complement $\mathcal N^c=\operatorname{Tr}_BU(\cdot)U^\dagger$). For every state $\rho$ on $A'$,
--   $$I_c(\rho,\mathcal N)=H(\mathcal N(\rho))-H(\mathcal N^c(\rho))\le\log_2|A'|.$$
--
--   Differences from the source:
--   - encoding: any channel N : A′ → B, with Ic(ρ, N) = H(N(ρ)) − H(N^c(ρ)) for a fixed isometric extension → any isometry U : Matrix (B × E) A′ ℂ (any finite E), chanCoherentInfo U ρ = vnEntropy (isoChannel U ρ) − vnEntropy (isoComplement U ρ); reason: every channel has an isometric extension, and the source defines Ic(ρ, N) through one (p. 46); the bound is stated for every extension
-- source:
--   arXiv:quant-ph/0506050v1, Property (§3.4, Ic(ρ, N) ≤ log |A′|), p. 48

import Mathlib
import Definitions.hex_33.hex_84.Def_YardMAC_Degradable_Channels

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms

/-- Property (§3.4, `I_c(ρ, N) ≤ log |A′|`), p. 48 (PDF 57). For every channel `N : A′ → B`,
given by any isometric extension `U : A′ → BE` (`N = Tr_E U(·)U†`), and every input state `ρ` on
`A′`: `I_c(ρ, N) = H(N(ρ)) − H(N^c(ρ)) ≤ log₂ |A′|`. -/
theorem property_3_4_ic_le_log_dim {A' B E : Type*} [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] (U : Matrix (B × E) A' ℂ) (hU : IsIsometry U)
    (ρ : Matrix A' A' ℂ) (hρ : IsDensityMatrix ρ) :
    chanCoherentInfo U ρ ≤ Real.logb 2 (Fintype.card A') := by sorry

end YardMAC.Degradable
