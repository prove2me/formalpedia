-- Prove2me | Theorems.hex_c4.hex_62.Thm_LocalDecodersFT_lemma_5_7
-- name    : LocalDecodersFT.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:32.163402+00:00
-- url     : https://prove2.me/theorems/c4624e9a-a1d2-5a22-96a4-5759c64a3d6e
-- title:
--   Lemma 5.7 — half-ball filling along a defect worldline
-- statement:
--   Let $X$ be a defect worldline of a run of the toric-code decoder ($q=3$) from the default configuration with finitely many initial errors, alive at the times $0,\dots,T$. Then for every $t\in[1,T]$ and every $\tau\in[t,T]$:
--   1. $B^{\nearrow}_{\rho_\tau}(X(t))\subseteq\operatorname{supp}m(\tau)$;
--   2. $B^{\nearrow}_{\rho_\tau,10}(X(t))\subseteq\operatorname{supp}m_{10}(\tau)$;
--   3. $B^{\nearrow}_{\rho_\tau,01}(X(t))\subseteq\operatorname{supp}m_{01}(\tau)$;
--
--   where $\rho_\tau=\lfloor(\tau+1)/3\rfloor$.
--
--   Every surviving defect is surrounded by a filled half-ball of messages whose radius grows linearly in time.
--
--   Differences from the source:
--   - generalization: a defect worldline alive exactly at t = 0, …, T in a run whose initial errors lie in a cluster of diameter W → every worldline alive at least at t = 0, …, T in a run with any finite set of initial errors; reason: the paper's worldlines satisfy the hypothesis; W enters only through finiteness
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 5.7, p. 42

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Lemma 5.7 (half-ball filling; arXiv:2609.11457v2, pp. 42-43). Let `X` be a defect worldline
of a run of the toric-code decoder (`q = 3`) from the default configuration with finitely many
initial errors, alive at the times `0, …, T`. Then for every `t ∈ [1, T]` and every `τ ∈ [t, T]`
the half-ball `B↗_{ρ_τ}(X(t))` is filled at time `τ`: `B↗_{ρ_τ}(X(t)) ⊆ supp m(τ)`,
`B↗_{ρ_τ,10}(X(t)) ⊆ supp m_{10}(τ)`, `B↗_{ρ_τ,01}(X(t)) ⊆ supp m_{01}(τ)`, where
`ρ_τ = ⌊(τ + 1)/3⌋`. -/
theorem lemma_5_7 (Ex Ey : Finset Z2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 (z2Indicator Ex) (z2Indicator Ey)) X T)
    (t τ : ℕ) (ht1 : 1 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ T) :
    HalfBallFilled (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ) ((τ + 1) / 3) (X t) := by sorry

end LocalDecodersFT
