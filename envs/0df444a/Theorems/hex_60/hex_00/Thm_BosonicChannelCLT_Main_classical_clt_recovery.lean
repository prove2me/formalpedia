-- Prove2me | Theorems.hex_60.hex_00.Thm_BosonicChannelCLT_Main_classical_clt_recovery
-- name    : BosonicChannelCLT.Main.classical_clt_recovery
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:52.539959+00:00
-- url     : https://prove2.me/theorems/6000cb7c-7799-5e45-846e-6cad75fdbc6c
-- title:
--   Recovery of the classical CLT from Theorem 1
-- statement:
--   Let $W$ be a centered $\mathbb C$-valued random variable with law $\mu$ and finite second moments: $\mathbb E|W|^2<\infty$ and $\mathbb EW=0$. Then:
--
--   1. the additive-noise channel $\mathcal N_W$ satisfies the hypotheses of Theorem 1;
--   2. there is the law $\nu$ of a centered complex Gaussian random variable $W_G$ such that:
--      - the real vector $(\operatorname{Re}W_G,\operatorname{Im}W_G)$ has the same covariance matrix as $(\operatorname{Re}W,\operatorname{Im}W)$;
--      - the Gaussification of $\mathcal N_W$, i.e. the Gaussian channel with the matrices of Eq. (13), is the Gaussian additive-noise channel $\mathcal N_{W_G}$;
--      - $W^{\boxplus n}=(W_1+\cdots+W_n)/\sqrt n$ converges in distribution to $W_G$: $\mathbb E[g(W^{\boxplus n})]\to\mathbb E[g(W_G)]$ for every bounded continuous $g:\mathbb C\to\mathbb R$.
--
--   This is the classical central limit theorem in $\mathbb R^2$, which the paper obtains as the special case of Theorem 1 for additive-noise channels.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - generalization: W with density p_W → W with an arbitrary probability law μ on ℂ; reason: every density defines a law; the statement specializes to it
--   - reading: W^{⊞n} converges to W_G → weak convergence of the laws of W^{⊞n} to the law of W_G (bounded continuous test functions); reason: the mode of convergence of the classical CLT
--   - reading: the parameters of the Gaussification from (13) coincide with those of N_{W_G} → N_{W_G} satisfies the Gaussian characteristic-function law with (gaussX N_W, gaussY N_W); reason: N_{W_G} is a Gaussian channel; equality of parameters is equality of the channel's law
--   - reading: N_W satisfies the assumptions of Theorem 1 (implicit in applying the theorem) → explicit conclusion CLTHypotheses (addNoise μ); reason: the paper applies Theorem 1 to N_W
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, CLT for bosonic quantum channels, p. 4 (paragraph after Theorem 1)

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Recovery of the classical CLT** (arXiv:2605.16782v1, CLT for bosonic quantum channels, p. 4).
Let `W` be a centered `ℂ`-valued random variable with law `μ` and finite second moments. Then the
additive-noise channel `N_W` satisfies the hypotheses of Theorem 1, and there is the law `ν` of a
centered complex Gaussian `W_G` with the covariance matrix of `W` such that the Gaussification
(Eq. (13)) of `N_W` is the Gaussian additive-noise channel `N_{W_G}` and
`W^{⊞n} = (W₁ + ⋯ + Wₙ)/√n` converges in distribution to `W_G`. -/
theorem classical_clt_recovery (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (h2 : MemLp (fun ω : ℂ => ω) 2 μ) (h0 : ∫ ω, ω ∂μ = 0) :
    CLTHypotheses (addNoise μ) ∧
    ∃ ν : Measure ℂ, IsCenteredGaussianLaw ν (lawCov μ) ∧
      IsGaussianChannelWith (gaussX (addNoise μ)) (gaussY (addNoise μ)) (addNoise ν) ∧
      ∀ g : BoundedContinuousFunction ℂ ℝ,
        Tendsto (fun n : ℕ => ∫ w, g w ∂(noiseConv μ n)) atTop (𝓝 (∫ w, g w ∂ν)) := by sorry

end BosonicChannelCLT.Main
