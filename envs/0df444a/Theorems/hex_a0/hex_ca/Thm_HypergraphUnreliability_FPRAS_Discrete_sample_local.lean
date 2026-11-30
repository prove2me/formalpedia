-- Prove2me | Theorems.hex_a0.hex_ca.Thm_HypergraphUnreliability_FPRAS_Discrete_sample_local
-- name    : HypergraphUnreliability.FPRAS.Discrete.sample_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:00:05.371081+00:00
-- url     : https://prove2.me/theorems/a0ca2c24-2297-421e-b37b-df7e19302bfc
-- title:
--   One sample of the discrete sampler reads only its own block of bits
-- statement:
--   Let $x$ be an input, $\mathrm{off}$ an offset, and $\omega,\omega'$ two bit streams with $\omega(\mathrm{off}+i)=\omega'(\mathrm{off}+i)$ for all $i<n^2\cdot\mathrm{chainBits}$, where $\mathrm{chainBits}=2mL\,Q$. Then the sample at offset $\mathrm{off}$ is the same on both streams:
--   $$Y(\omega,\mathrm{off})=Y(\omega',\mathrm{off}).$$
--
--   The protected chain of the pair $(a,b)$ reads the block $[\mathrm{off}+(an+b)\,\mathrm{chainBits},\ \mathrm{off}+(an+b+1)\,\mathrm{chainBits})$. These blocks lie inside the sample's window. Samples at disjoint windows are therefore independent under fair bits, which is what the batch averages and the median rely on.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §§7–8 (independent samples), here for the discrete sampler.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

namespace HypergraphUnreliability.FPRAS

theorem Discrete.sample_local (x : RawInstance) (ω ω' : ℕ → Bool) (off : ℕ)
    (h : ∀ i < Discrete.sampleBits x, ω (off + i) = ω' (off + i)) :
    Discrete.sampleValue x ω off = Discrete.sampleValue x ω' off := by sorry

end HypergraphUnreliability.FPRAS
