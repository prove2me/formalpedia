-- Prove2me | Theorems.hex_7d.hex_32.Thm_LeeYangGap_SpectralGap_reflection_vanishing
-- name    : LeeYangGap.SpectralGap.reflection_vanishing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:55.395455+00:00
-- url     : https://prove2.me/theorems/7d32dab1-96cd-4ee0-8fcd-6698af202244
-- title:
--   Low-order cancellation of the reflected partition functions
-- statement:
--   Let $Z_\epsilon$ be the Trotterized partition function with $M\ge2$ layers, $S\subseteq[n]$, $1\le k\le M-1$, and let $\sigma_m$ flip the sign of the variables $y_{i,m}$, $i\in S$. For any fixed point $w$, the polynomial in one complex variable
--   $$N(\lambda)=Z_\epsilon(\sigma_0\sigma_k\lambda w)\,Z_\epsilon(\lambda w)-Z_\epsilon(\sigma_0\lambda w)\,Z_\epsilon(\sigma_k\lambda w)$$
--   is divisible by $\lambda^{d_k}$, where $d_k=\min(k,M-k)+1$.
--
--   Every monomial of degree below $d_k$ either avoids layer $0$ or layer $k$, or leaves a dead layer in both imaginary-time arcs between them; in the latter case the restricted trace factorizes into two arcs (Eq. (21) of the source) and the four products cancel. This is the cluster property of Lemma 6 in the form needed for Proposition 8.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 6 and its proof (Eq. (21)), used in Proposition 8

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem reflection_vanishing {n : ℕ} (B : System n) (β : ℝ) (S : Finset (Fin n)) (M : ℕ)
    (hM : 2 ≤ M) (k : ℕ) (hk : 1 ≤ k) (hkM : k < M) (w : LayerVariables n M) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ,
      trotterPartition B β M (reflectLayer S 0 (reflectLayer S k (fun l => z * w l))) *
          trotterPartition B β M (fun l => z * w l) -
        trotterPartition B β M (reflectLayer S 0 (fun l => z * w l)) *
          trotterPartition B β M (reflectLayer S k (fun l => z * w l)) =
        z ^ layerDistance M k * q.eval z := by sorry
end LeeYangGap.SpectralGap
