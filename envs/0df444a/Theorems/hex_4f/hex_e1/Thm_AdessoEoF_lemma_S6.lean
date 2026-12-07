-- Prove2me | Theorems.hex_4f.hex_e1.Thm_AdessoEoF_lemma_S6
-- name    : AdessoEoF.lemma_S6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:15.295491+00:00
-- url     : https://prove2.me/theorems/4fe1f85a-1f57-53f6-8b1a-edef2349cf62
-- title:
--   Lemma S6 — entropy along local-filter curves is $C^2$, with truncation limits
-- statement:
--   Let $A$ and $B$ consist of $m$ modes each. Let $C$ be a Hilbert–Schmidt coefficient operator with Schmidt decomposition $C=\sum_lc_l\,u_lv_l^{\mathsf T}$ ($c$ decreasing, $p_l=c_l^2$) such that $\sum_lp_l(1+\ln^2p_l)<\infty$, let $X$ and $Y$ be bounded operators on $A$ and $B$, and let
--
--   $$
--   \Phi(s,t)=\mathrm{Tr}\,h(C_{s,t}C_{s,t}^\dagger),\qquad h(z)=z\ln z,\qquad C_{s,t}=(I+sX)C(I+tY)^{\mathsf T}.
--   $$
--
--   Then $\Phi$ is twice continuously differentiable near $(0,0)$, and its second derivatives are the limits of those obtained by replacing $C$ with its Schmidt truncations $C_n=\sum_{l<n}c_l\,u_lv_l^{\mathsf T}$.
--
--   It justifies the second variations of the entropy used in the proof of Theorem 2.
--
--   Differences from the source:
--   - encoding: near $(0,0)$ → on an open neighbourhood $U$ of $(0,0)$ in $\mathbb R^2$; reason: same content
--   - reading: the second derivatives are the limits of those obtained with the truncations $C_n$ → for all large $n$ the truncated functional is $C^2$ on $U$ and its second derivative converges pointwise on $U$ to that of $\Phi$; reason: the limit statement requires the truncated second derivatives to exist on the same neighbourhood
--   - reading: In particular, the second variations ... yield the constrained second variation used in Eqs. (S85)–(S86) → not a separate clause; reason: the sentence interprets the limit statement through Eq. (S83)
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Lemma S6, p. 14

import Mathlib
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Definitions.hex_48.hex_74.Def_AdessoEoF_LocalFilter

open Filter Topology

namespace AdessoEoF

/-- **Lemma S6 (entropy variations under local filters).** arXiv:2608.01909v3, Lemma S6, p. 14.
Let `A`, `B` consist of `m` modes each, let `C` be a Hilbert–Schmidt coefficient operator with a
Schmidt decomposition `C = ∑ₗ cₗ uₗ vₗᵀ` (`c` decreasing, `pₗ = cₗ²`) such that
`∑ₗ pₗ(1 + ln² pₗ) < ∞`, let `X`, `Y` be bounded operators on `A` and `B`, and
`Φ(s, t) = Tr h(C_{s,t} C_{s,t}†)`, `h(z) = z ln z`, `C_{s,t} = (I + sX) C (I + tY)ᵀ`. Then there is
an open neighbourhood `U` of `(0, 0)` on which `Φ` is twice continuously differentiable, and on
which the second derivatives of `Φ` are the limits of those of `Φₙ` (the same functional built
from the Schmidt truncations `Cₙ = ∑_{l<n} cₗ uₗ vₗᵀ`, which are `C²` on `U` for all large `n`). -/
theorem lemma_S6 (m : ℕ) (C : Occ (Fin m) → Occ (Fin m) → ℂ) (c : ℕ → ℝ)
    (u v : ℕ → Occ (Fin m) → ℂ) (hS : IsSchmidt C c u v) (hc : Antitone c)
    (hlog : Summable (fun l => c l ^ 2 * (1 + Real.log (c l ^ 2) ^ 2)))
    (X Y : lp (fun _ : Occ (Fin m) => ℂ) 2 →L[ℂ] lp (fun _ : Occ (Fin m) => ℂ) 2) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ((0 : ℝ), (0 : ℝ)) ∈ U ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ => trH (filtered C X Y p.1 p.2)) U ∧
      ∃ N : ℕ,
        (∀ n, N ≤ n →
          ContDiffOn ℝ 2 (fun p : ℝ × ℝ => trH (filtered (truncC c u v n) X Y p.1 p.2)) U) ∧
        ∀ p ∈ U, Tendsto
          (fun n => iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ => trH (filtered (truncC c u v n) X Y p.1 p.2)) p)
          atTop (𝓝 (iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ => trH (filtered C X Y p.1 p.2)) p)) := by sorry

end AdessoEoF
