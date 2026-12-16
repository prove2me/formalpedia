-- Prove2me | Theorems.hex_92.hex_d8.Thm_Werner2Copy_lemma_3_1
-- name    : Werner2Copy.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:29.985476+00:00
-- url     : https://prove2.me/theorems/92d8f35b-9750-58ca-b007-1748d118c65d
-- title:
--   Lemma 3.1 — 2-copy undistillability of $\rho_{-1/2}$ ⇔ (9) ⇔ $S_V^*S_V\le2I_{\mathcal K}+P_V$ ⇔ the Schur-complement conditions (11)
-- statement:
--   For $d\ge2$ the following are equivalent.
--
--   1. The Werner state $\rho_{-1/2}$ is 2-copy undistillable.
--   2. For every Hilbert–Schmidt orthonormal pair $V_1,V_2\in M_d(\mathbb C)$ and every $W=(W_1,W_2)\in\mathcal K$,
--   $$\Big\|\sum_iV_i^*W_i\Big\|_2^2+\Big\|\sum_iW_iV_i^*\Big\|_2^2\le2\sum_i\|W_i\|_2^2+\tfrac12\Big|\sum_i\mathrm{Tr}(V_i^*W_i)\Big|^2.\tag{9}$$
--   3. For every Hilbert–Schmidt orthonormal pair $V$, $S_V^*S_V\le2I_{\mathcal K}+P_V$ (10), i.e. $\langle W,S_V^*S_VW\rangle_{\mathcal K}\le\langle W,(2I_{\mathcal K}+P_V)W\rangle_{\mathcal K}$ for all $W\in\mathcal K$.
--   4. For every Hilbert–Schmidt orthonormal pair $V$: $h_V\le3$, $2I_{V^\perp}-K_V\ge0$ and $|g_V\rangle\langle g_V|\le(3-h_V)(2I_{V^\perp}-K_V)$ (11), i.e. for all $W\in V^\perp$, $\langle W,(2I-K_V)W\rangle_{\mathcal K}\ge0$ and $|\langle g_V,W\rangle_{\mathcal K}|^2\le(3-h_V)\langle W,(2I-K_V)W\rangle_{\mathcal K}$.
--
--   Differences from the source:
--   - encoding: "2-copy undistillable" (the criterion of p. 1 / p. 7) → `¬ WernerTwoCopy.TwoCopyDistillable (WernerTwoCopy.werner d (-1/2))`; reason: the paper takes the Schmidt-rank-two criterion as its working definition; the published definition states it
--   - encoding: operator inequalities (10) on $\mathcal K$ and (11) on $V^\perp$ → inequalities of the real parts of the quadratic forms, over all $W\in\mathcal K$, resp. all $W$ with $\langle V,W\rangle_{\mathcal K}=0$; $|g\rangle\langle g|\le cA$ as $|\langle g,W\rangle|^2\le c\langle W,AW\rangle$; reason: for Hermitian operators $A\le B$ iff $\langle W,AW\rangle\le\langle W,BW\rangle$ for every $W$; all forms involved are real
--   - encoding: $h_V=\tfrac12\langle V,S_V^*S_VV\rangle\in\mathbb C$ → `hV V` $=\tfrac12\,\mathrm{Re}\langle V,S_V^*S_VV\rangle_K\in\mathbb R$; reason: the value equals $\tfrac12\|S_VV\|_K^2$, which is real, so taking the real part changes nothing
--   - encoding: pairs $V=(V_1,V_2)$ indexed by $1,2$ → `KSp d = Fin 2 → Matrix (Fin d) (Fin d) ℂ`, indices $0,1$; $S_V^*$ written explicitly as $Z\mapsto(V_iZ_1+Z_2V_i)_i$; reason: re-indexing; the explicit formula is the adjoint of $S_V$ for $\langle\cdot,\cdot\rangle_K$
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Lemma 3.1, p. 8

import Mathlib
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_60.hex_b4.Def_Werner2Copy_K

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-- **Lemma 3.1**, arXiv:2607.21367v3, p. 8. For `d ≥ 2` the following are equivalent.
(1) `ρ_{−1/2}` is 2-copy undistillable.
(2) For every Hilbert–Schmidt orthonormal pair `V1, V2` and every `W = (W1, W2) ∈ K`,
`‖Σ_i V_i* W_i‖₂² + ‖Σ_i W_i V_i*‖₂² ≤ 2 Σ_i ‖W_i‖₂² + ½ |Σ_i Tr(V_i* W_i)|²` (Eq. (9)).
(3) For every Hilbert–Schmidt orthonormal pair `V`, `S_V* S_V ≤ 2 I_K + P_V` (Eq. (10)), written as
the inequality of quadratic forms `⟨W, S_V* S_V W⟩_K ≤ ⟨W, (2 I_K + P_V) W⟩_K` for all `W ∈ K`.
(4) For every Hilbert–Schmidt orthonormal pair `V`, `h_V ≤ 3`, `2 I_{V⊥} − K_V ≥ 0` and
`|g_V⟩⟨g_V| ≤ (3 − h_V)(2 I_{V⊥} − K_V)` (Eq. (11)), the last two as quadratic forms on
`V⊥ = {W : ⟨V, W⟩_K = 0}`: `⟨W, (2I − K_V) W⟩_K ≥ 0` and
`|⟨g_V, W⟩_K|² ≤ (3 − h_V) ⟨W, (2I − K_V) W⟩_K`. -/
theorem lemma_3_1 (d : ℕ) (hd : 2 ≤ d) :
    List.TFAE
      [¬ WernerTwoCopy.TwoCopyDistillable (WernerTwoCopy.werner d (-1 / 2)),
       ∀ V : KSp d, IsHSOrthonormal V → ∀ W : KSp d,
         WernerTwoCopy.frobSq (∑ i, (V i)ᴴ * W i) + WernerTwoCopy.frobSq (∑ i, W i * (V i)ᴴ) ≤
           2 * ∑ i, WernerTwoCopy.frobSq (W i) + (1 / 2) * ‖∑ i, trace ((V i)ᴴ * W i)‖ ^ 2,
       ∀ V : KSp d, IsHSOrthonormal V → ∀ W : KSp d,
         (innerK W (SOpAdj V (SOp V W))).re ≤ (innerK W ((2 : ℂ) • W + projV V W)).re,
       ∀ V : KSp d, IsHSOrthonormal V →
         hV V ≤ 3 ∧
         (∀ W : KSp d, innerK V W = 0 → 0 ≤ (innerK W ((2 : ℂ) • W - KV V W)).re) ∧
         (∀ W : KSp d, innerK V W = 0 →
           ‖innerK (gV V) W‖ ^ 2 ≤ (3 - hV V) * (innerK W ((2 : ℂ) • W - KV V W)).re)] := by sorry

end Werner2Copy
