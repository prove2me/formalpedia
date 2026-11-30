-- Prove2me | Theorems.hex_a7.hex_95.Thm_ExplicitTensorBarrier694_Explicit_Found_borderRank_transform_le
-- name    : ExplicitTensorBarrier694.Explicit.Found.borderRank_transform_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:33.359212+00:00
-- url     : https://prove2.me/theorems/a7953d91-81b5-47ff-85d9-40dad2b8bdde
-- title:
--   Restriction cannot increase border rank
-- statement:
--   Let $T\in\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^c$ and let $P\in\mathbb C^{a'\times a}$, $Q\in\mathbb C^{b'\times b}$, $R\in\mathbb C^{c'\times c}$ be arbitrary complex matrices. Let $T'=(P\otimes Q\otimes R)T$ be the tensor with entries
--
--   $$T'_{ijk}=\sum_{i_0,j_0,k_0}P_{ii_0}\,Q_{jj_0}\,R_{kk_0}\,T_{i_0j_0k_0}.$$
--
--   Then
--
--   $$\underline{\operatorname R}(T')\le\underline{\operatorname R}(T).$$
--
--   This is the standard monotonicity of border rank under restriction (applying linear maps to the three factors). It covers restriction of the first factor to a dual subspace, change of bases, and removal of zero padding, all used in Section 3 of the source (restriction cannot increase border rank, p.10; zero-padding preserves border rank, p.11).
-- source:
--   Lovitz, Explicit tensors beyond the linear flattening barrier, STOC 2027 submission #694, p.10 (proof of Lemma 3.4: restriction cannot increase border rank) and p.11 (proof of Theorem 3.5: zero-padding), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/694.pdf

import Mathlib
import Definitions.hex_d3.hex_a6.Def_ExplicitTensorBarrier694_Explicit_Tensors

namespace ExplicitTensorBarrier694.Explicit.Found

open ExplicitTensorBarrier694.Explicit

theorem borderRank_transform_le {a b c a' b' c' : ℕ} (T : Tensor a b c)
    (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) :
    borderRank (fun i j k => ∑ i₀, ∑ j₀, ∑ k₀, P i i₀ * Q j j₀ * R k k₀ * T i₀ j₀ k₀ :
      Tensor a' b' c') ≤ borderRank T := by sorry

end ExplicitTensorBarrier694.Explicit.Found
