-- Prove2me | Theorems.hex_4d.hex_92.Thm_KeylQIT_Cloning_theorem_7_2_1
-- name    : KeylQIT.Cloning.theorem_7_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:31.839369+00:00
-- url     : https://prove2.me/theorems/4d9226fa-9b8e-582e-91b3-7da176320443
-- title:
--   Theorem 7.2.1 (corrected: (7.42) missing $+1/d$; $F_{c,1}$ uniqueness for $N\ge1$): the Werner cloner uniquely maximizes $F_{c,1}$ and $F_{c,\rm all}$
-- statement:
--   Let $\mathcal H=\mathbb C^d$ with $d\ge1$, and let $N\le M$ with $M\ge1$. Let $\hat T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H_+^{\otimes N})$ be the Werner cloner, $\hat T^*(\rho)=\frac{d[N]}{d[M]}S_M(\rho\otimes1)S_M$ (7.41), where $d[k]=\dim\mathcal H_+^{\otimes k}$ and $S_M$ is the projection onto $\mathcal H_+^{\otimes M}$. Then:
--   1. $\hat T$ is a channel of the form (7.40);
--   2. $F_{c,1}(\hat T)=F_{c,1}(N,M)$, the supremum of $F_{c,1}(T)$ over all channels $T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H^{\otimes N})$;
--   3. $F_{c,1}(N,M)=\frac1d+\frac{d-1}{d}\,\frac{N}{N+d}\,\frac{M+d}{M}$;
--   4. $F_{c,1}(T)\le F_{c,1}(\hat T)$ for every channel $T$ of the form (7.40);
--   5. if $N\ge1$, $\hat T$ is the unique maximizer of $F_{c,1}$: a channel $T$ of the form (7.40) with $F_{c,1}(T)=F_{c,1}(\hat T)$ equals $\hat T$;
--   6. $F_{c,\rm all}(\hat T)=F_{c,\rm all}(N,M)$, the supremum of $F_{c,\rm all}(T)$ over all channels;
--   7. $F_{c,\rm all}(N,M)=d[N]/d[M]$ (7.43);
--   8. $F_{c,\rm all}(T)\le F_{c,\rm all}(\hat T)$ for every channel $T$ of the form (7.40);
--   9. $\hat T$ is the unique maximizer of $F_{c,\rm all}$: a channel $T$ of the form (7.40) with $F_{c,\rm all}(T)=F_{c,\rm all}(\hat T)$ equals $\hat T$.
--
--   The $F_{c,\rm all}$ clauses overlap the Open platform goal `QAlgorithms.Papers.Independent.Support21.P16.unique_optimal_cloner` (stated there for $N<M$ and trace-preserving Bose-input maps in the Schrödinger picture); they are stated here so that the item covers the whole theorem.
--
--   Differences from the source:
--   - correction: (7.42) $F_{c,1}(N,M)=\frac{d-1}d\frac N{N+d}\frac{M+d}M$ → $F_{c,1}(N,M)=\frac1d+\frac{d-1}d\frac N{N+d}\frac{M+d}M$; reason: the printed value is $(d-1)/d<1$ at $M=N$, where the identity has fidelity $1$, and $1/3$ at $d=2,N=1,M=2$, below the trivial $1/2$ and against the known $5/6$; the repaired value is Werner's (ref. [167], and Keyl–Werner [98]), $=\frac NM+\frac{(M-N)(N+1)}{M(N+d)}$
--   - reading: (7.2) $\inf_{j=1,\dots,N}$ → $j$ ranges over the $M$ output sites; reason: $\sigma^{(j)}\in\mathcal B(\mathcal H^{\otimes M})$ (7.1) is defined for $j\le M$, and (7.2) \"measures the worst one particle fidelity of the output state\"
--   - reading: (7.10) $F_{\#,\natural}(N,M)=\inf_TF_{\#,\natural}(T)$ → the supremum over channels; reason: the text calls it \"the maximal value\" and says \"the supremum is taken over all channels\"
--   - reading: $N$ inputs, $M$ outputs (no range stated) → $N\le M$ and $M\ge1$; reason: (7.41) needs $\rho\otimes1$ on $M\ge N$ sites, and (7.42) divides by $M$
--   - correction: uniqueness of the $F_{c,1}$ maximizer for every $N$ → assumed only for $N\ge1$; reason: at $N=0$, $d\ge2$, $M\ge2$ the maximally mixed state $1/d^M$ (a channel $\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathbb C)$ of the form (7.40)) attains $F_{c,1}=1/d$ like $\hat T^*=S_M/d[M]$, so this uniqueness fails there; every other clause, the $F_{c,\rm all}$ uniqueness included, is kept at $N=0$
--   - encoding: $\mathcal H=\mathbb C^d$ → $0<d$; reason: for $d=0$ there are no pure states
--   - encoding: $T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H_+^{\otimes N})$ (7.40) → linear CP $T$ into $\mathcal B(\mathcal H^{\otimes N})$ with $S_NT(A)S_N=T(A)$ and $T(1)=S_N$; reason: the same maps, via the inclusion $\mathcal B(\mathcal H_+^{\otimes N})=S_N\mathcal B(\mathcal H^{\otimes N})S_N$
--   - encoding: $\hat T$ given by $\hat T^*$ on states of $\mathcal H_+^{\otimes N}$ → Heisenberg dual of $\rho\mapsto\frac{d[N]}{d[M]}S_M(\rho\otimes1)S_M$ on all of $\mathcal B(\mathcal H^{\otimes N})$; reason: $S_M(\rho\otimes1)S_M$ depends only on $S_N\rho S_N$, so the dual is the (7.40) map with Schrödinger form (7.41)
--   - encoding: $d[k]=\dim\mathcal H_+^{\otimes k}$ → $\binom{k+d-1}{k}$ (published `symDimension`); reason: the dimension of the symmetric power
--   - encoding: $\inf_{\sigma\text{ pure}}\operatorname{tr}(\sigma^{(j)}T^*(\sigma^{\otimes N}))$ and $\inf_{\sigma\text{ pure}}\operatorname{tr}(\sigma^{\otimes M}T^*(\sigma^{\otimes N}))$ → infima over unit vectors of $\operatorname{Re}\operatorname{tr}(T(\sigma^{(j)})\sigma^{\otimes N})$ and $\operatorname{Re}\operatorname{tr}(T(\sigma^{\otimes M})\sigma^{\otimes N})$; reason: (7.38); the trace is real for completely positive $T$
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 7.2.1, p. 100

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_46.hex_df.Def_KeylQIT_Cloning_Basic

open MixedCloning.Optimal

namespace KeylQIT.Cloning

/-- Keyl, arXiv:quant-ph/0202122v1, Theorem 7.2.1, p. 100 (corrected: (7.42) missing `+ 1/d`;
`F_{c,1}` uniqueness needs `N ≥ 1`). For `H = ℂ^d`, `N ≤ M` and `M ≥ 1` outputs, the Werner cloner
`T̂ : B(H^{⊗M}) → B(H_+^{⊗N})`, the dual of `T̂*(ρ) = (d[N]/d[M]) S_M (ρ ⊗ 1) S_M` (7.41), is a
channel of the form (7.40), and:
* `F_{c,1}(T̂)` (7.2) equals the optimal value `F_{c,1}(N, M) = sup_T F_{c,1}(T)` over all channels
  `T : B(H^{⊗M}) → B(H^{⊗N})` (7.10); that value is `1/d + ((d − 1)/d) (N/(N + d)) ((M + d)/M)`;
  `T̂` maximizes `F_{c,1}` among the channels of the form (7.40); and, for `N ≥ 1` inputs, it is the
  only channel of the form (7.40) that does;
* `F_{c,all}(T̂)` (7.3) equals the optimal value `F_{c,all}(N, M)`, which is `d[N]/d[M]` (7.43);
  `T̂` maximizes `F_{c,all}` among the channels of the form (7.40), and it is the only one that does. -/
theorem theorem_7_2_1 (d N M : ℕ) (hd : 0 < d) (hM : 1 ≤ M) (hNM : N ≤ M) :
    IsBoseChannel d N M (wernerCloner d N M hNM) ∧
    Fc1 (wernerCloner d N M hNM) = optimalFc1 d N M ∧
    optimalFc1 d N M =
      1 / (d : ℝ) + ((d : ℝ) - 1) / d * ((N : ℝ) / ((N : ℝ) + d)) * (((M : ℝ) + d) / M) ∧
    (∀ T : Op (Word (Fin d) M) → Op (Word (Fin d) N),
      IsBoseChannel d N M T → Fc1 T ≤ Fc1 (wernerCloner d N M hNM)) ∧
    (1 ≤ N → ∀ T : Op (Word (Fin d) M) → Op (Word (Fin d) N),
      IsBoseChannel d N M T → Fc1 T = Fc1 (wernerCloner d N M hNM) →
        T = wernerCloner d N M hNM) ∧
    FcAll (wernerCloner d N M hNM) = optimalFcAll d N M ∧
    optimalFcAll d N M = (symDimension d N : ℝ) / (symDimension d M : ℝ) ∧
    (∀ T : Op (Word (Fin d) M) → Op (Word (Fin d) N),
      IsBoseChannel d N M T → FcAll T ≤ FcAll (wernerCloner d N M hNM)) ∧
    (∀ T : Op (Word (Fin d) M) → Op (Word (Fin d) N),
      IsBoseChannel d N M T → FcAll T = FcAll (wernerCloner d N M hNM) →
        T = wernerCloner d N M hNM) := by sorry

end KeylQIT.Cloning
