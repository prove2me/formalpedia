-- Prove2me | Theorems.hex_77.hex_17.Thm_KeylQIT_Cloning_theorem_7_2_2
-- name    : KeylQIT.Cloning.theorem_7_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:13.106072+00:00
-- url     : https://prove2.me/theorems/7717aee1-4097-51a2-9340-4a3852fdafad
-- title:
--   Theorem 7.2.2 (corrected: (7.53) case conditions exchanged, exponent $2\beta(K-2s)$): the optimal purifier $\hat Q$ maximizes $F_{R,1}$ and $F_{R,\rm all}$, values (7.51)
-- statement:
--   Let $\mathcal H=\mathbb C^2$, $\beta>0$, $\vartheta=\tanh\beta$, $N\ge0$ and $M\ge1$. A spin decomposition (7.24) of $\mathcal H^{\otimes N}$ exists, and for every spin decomposition the optimal purifier $\hat Q:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H^{\otimes N})$ of (7.49)–(7.50) satisfies:
--   1. $\hat Q$ is a channel;
--   2. $F_{R,1}(\hat Q)=F_{R,1}(N,M)$, the supremum of $F_{R,1}(T)$ (7.5) over all channels $T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H^{\otimes N})$;
--   3. $F_{R,\rm all}(\hat Q)=F_{R,\rm all}(N,M)$, the supremum of $F_{R,\rm all}(T)$ (7.6) over all channels;
--   4. $F_{R,1}(N,M)=\sum_sw_N(s)f_1(M,\beta,s)$ (7.51), with $w_N(s)$ from (7.47) and $f_1$ from (7.52);
--   5. $F_{R,\rm all}(N,M)=\sum_sw_N(s)f_{\rm all}(M,\beta,s)$ (7.51), where, with $c=\frac{1-e^{-2\beta}}{1-e^{-(4s+2)\beta}}$, $f_{\rm all}(M,\beta,s)=\frac{2s+1}{M+1}c$ for $M\ge2s$ and $f_{\rm all}(M,\beta,s)=c\binom{2s}{M}^{-1}\sum_{K=0}^{2s}\binom KMe^{2\beta(K-2s)}$ for $M<2s$ ((7.53), corrected).
--
--   The sums run over $2s\in\{N,N-2,\dots\}$, $2s\ge0$. The $F_{R,\rm all}$ clauses overlap the Open platform goal `KWPurify.Rate.theorem_5_1`; they are stated here so that the item covers the whole theorem.
--
--   Differences from the source:
--   - correction: (7.53) $f_{\rm all}=\frac{2s+1}{M+1}c$ for $M\le2s$ and $c\binom{2s}M^{-1}\sum_K\binom KMe^{2\beta(K-s)}$ for $M>2s$ → $\frac{2s+1}{M+1}c$ for $M\ge2s$ and $c\binom{2s}M^{-1}\sum_{K=0}^{2s}\binom KMe^{2\beta(K-2s)}$ for $M<2s$; reason: as printed the second case divides by $\binom{2s}M=0$ (e.g. $N=1$, $M=2$), and the first exceeds $1$ for $M<2s$ (e.g. $M=1$, $2s=4$, $\beta$ large: $\approx5/2$); the cloner branch of (7.50) gives $\frac{d[2s]}{d[M]}\langle0^{2s}|\rho_s(\beta)|0^{2s}\rangle=\frac{2s+1}{M+1}c$ for $M\ge2s$, and the partial-trace branch gives $\sum_K\frac{\sinh\beta}{\sinh((2s+1)\beta)}e^{2\beta(K-s)}\binom KM/\binom{2s}M$, which is the corrected form (checked by hand at $2s=2$, $M=1$; the two cases agree at $M=2s$)
--   - reading: (7.5) $\inf_{j=1,\dots,N}$ → $j$ ranges over the $M$ output sites; reason: $\sigma^{(j)}\in\mathcal B(\mathcal H^{\otimes M})$ (7.1) is defined for $j\le M$
--   - reading: (7.10) $\inf_T$ → the supremum over channels; reason: the text calls it \"the maximal value\" and says \"the supremum is taken over all channels\"
--   - reading: $Q_s^*[\rho(\beta)^{\otimes N}]=\rho_s(\beta)$ (7.48) → $Q_s^*(\rho)=\operatorname{tr}_{\mathcal K_{N,s}}(P_s\rho P_s)$, which gives $w_N(s)\rho_s(\beta)$; reason: the weight $w_N(s)$ that (7.48) omits is the one carried in (7.49), by (7.46)
--   - encoding: $\hat Q$ given by $\hat Q^*$ on $\rho(\beta)^{\otimes N}$ through $P_s\mathcal H^{\otimes N}\cong\mathcal H_s\otimes\mathcal K_{N,s}$ (7.24) → Heisenberg dual of $\rho\mapsto\sum_i\hat T^*_{2s_i\to M}(V_i^*\rho V_i)$, for every spin decomposition $(V_i)$; reason: the identification (7.24) is fixed only up to a unitary on $\mathcal K_{N,s}$, which leaves $\hat Q$ unchanged; on $\rho(\beta)^{\otimes N}$ this is (7.49)
--   - generalization: (no existence clause) → the conclusion also asserts that a spin decomposition exists; reason: rules out an empty quantification; the book asserts (7.24) on p. 97
--   - reading: the pseudo-temperature $\beta$ with $\vartheta=\tanh\beta$ (7.44)–(7.45) → $\beta>0$ real, noise $\tanh\beta$; reason: purification of a noisy pure state is the case $\vartheta=\tanh\beta\in(0,1)$; $\coth\beta$ in (7.52) is undefined at $\beta=0$, and for $\beta<0$ the value (7.51) is below $1/2$ (at $N=M=1$ it is $(1+\vartheta)/2$), less than the value $1/2$ of the channel with output $1/2^M$
--   - encoding: $M$ outputs → $M\ge1$; reason: (7.52) divides by $M$
--   - encoding: sum over $s\in\{N/2,N/2-1,\dots\}$ → sum over $k=2s\in\{0,\dots,N\}$ with $k\equiv N\pmod2$; reason: the same index set (7.21)
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 7.2.2, p. 102

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_46.hex_df.Def_KeylQIT_Cloning_Basic
import Definitions.hex_a0.hex_db.Def_KeylQIT_Cloning_Purifier

open MixedCloning.Optimal

namespace KeylQIT.Cloning

/-- Keyl, arXiv:quant-ph/0202122v1, Theorem 7.2.2, p. 102 (corrected: (7.53) case conditions
exchanged, exponent `2β(K − 2s)`). Qubits (`H = ℂ²`), noise `ϑ = tanh β` with `β > 0`, `N` inputs and
`M ≥ 1` outputs. A spin decomposition (7.24) of `H^{⊗N}` exists, and for every one the optimal
purifier `Q̂` (7.49)–(7.50) is a channel `B(H^{⊗M}) → B(H^{⊗N})` that maximizes both purification
fidelities: `F_{R,1}(Q̂)` (7.5) equals the optimal value `F_{R,1}(N, M) = sup_T F_{R,1}(T)` (7.10) and
`F_{R,all}(Q̂)` (7.6) equals `F_{R,all}(N, M)`; and (7.51) `F_{R,1}(N, M) = Σ_s w_N(s) f_1(M, β, s)`,
`F_{R,all}(N, M) = Σ_s w_N(s) f_all(M, β, s)`, with `w_N` from (7.47), `f_1` from (7.52) and `f_all`
from (7.53) (corrected), the sums over `2s ∈ {N, N − 2, …} ≥ 0`. -/
theorem theorem_7_2_2 (N M : ℕ) (hM : 1 ≤ M) (β : ℝ) (hβ : 0 < β) :
    Nonempty (SpinDecomposition N) ∧
    ∀ D : SpinDecomposition N,
      IsChannel (optimalPurifier D M) ∧
      FR1 (Real.tanh β) (optimalPurifier D M) = optimalFR1 2 N M (Real.tanh β) ∧
      FRAll (Real.tanh β) (optimalPurifier D M) = optimalFRAll 2 N M (Real.tanh β) ∧
      optimalFR1 2 N M (Real.tanh β) = ∑ k ∈ spinLabels N, weightW N k β * f1 M k β ∧
      optimalFRAll 2 N M (Real.tanh β) = ∑ k ∈ spinLabels N, weightW N k β * fAll M k β := by sorry

end KeylQIT.Cloning
