-- Prove2me | Theorems.hex_9b.hex_1b.Thm_SmoothEntropyHT_averaged_capacity
-- name    : SmoothEntropyHT.averaged_capacity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:30.485999+00:00
-- url     : https://prove2.me/theorems/9b1b1ccf-dd76-5584-9137-9429ef743799
-- title:
--   Sec. V B — averaged channels: $C^*(\mathbf W)=\max_iC^*(W_i)=\sup_p\max_i\chi(W_i,p)$ (corrected: $P_f(X)$ for the misprinted $M_f(X)$ in (28))
-- statement:
--   Let $W_i:X\to D(H_B)$, $i=1,\dots,K$, be channels and $\gamma_i>0$ with $\sum_i\gamma_i=1$, and let $\mathbf W$ be the averaged channel $W^{(n)}=\sum_{i=1}^K\gamma_iW_i^{\otimes n}$ (46). Then its strong converse capacity is
--   $$C^*(\mathbf W)=\max_{1\le i\le K}C^*(W_i)=\sup_{p\in P_f(X)}\max_{1\le i\le K}\chi(W_i,p),$$
--   where $C^*(W_i)$ is the strong converse capacity of the memoryless channel $W_i$ and $\chi(W_i,p)=D(\rho_{XB}(p)\|\rho_X(p)\otimes\rho_B(p))$ for $W_i$; and this common value is $\max_i\chi^*(W_i)$.
--
--   Differences from the source:
--   - generalization: C*(W) = max_i C*(W_i) = sup_p max_i chi(W_i, p) (display, p. 15) → the same chain and the further conjunct sup_p max_i chi(W_i, p) = max_i chi*(W_i); reason: the section's argument proves C*(W) = max_i chi*(W_i) (pp. 15-16); dropping the last conjunct gives the printed statement
--   - correction: chi*(W) = sup over p in M_f(X) (Eq. (28)) → sup over p in P_f(X) (FinDist X); reason: M_f(X) is defined nowhere; (25), which (28) specializes, and the proofs (pp. 10, 14) use P_f(X)
--   - encoding: code sequences {C^(n)}, n = 1, 2, ... → CodeSeq: C k is the code for n = k + 1 uses, rate liminf log M_{k+1} / (k + 1); reason: the same sequences and rates
--   - encoding: C* = inf of R such that ... → sInf over real R in EReal (inf of the empty set = +inf); reason: no junk value of R's sInf
--   - encoding: the classical register H_X with orthonormal basis {|x>}, x in X → the span of |x> for x in the support of p; reason: the vectors with p(x) = 0 do not enter rho_XB(p), and the divergences do not depend on the embedding
--   - encoding: max over i = 1..K → iSup over Fin K in EReal; reason: finite nonempty index set (the weights sum to 1)
--   - encoding: capacities and Holevo quantities with values in [-inf, +inf] (log 0 = -inf, +inf off support) → capacities and Holevo quantities valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Averaged channels: C*(W) = max_i C*(W_i) = sup_p max_i χ(W_i, p) (Sec. V B), p. 15

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Sec. V B, p. 15: for the averaged channel `W^{(n)} = Σ_{i=1}^K γ_i W_i^{⊗n}` with all
`γ_i > 0`, `Σ_i γ_i = 1`, the strong converse capacity is
`C*(W) = max_i C*(W_i) = sup_{p ∈ P_f(X)} max_i χ(W_i, p)`, and this also equals
`max_i χ*(W_i)` (`χ(W_i, p)` the Holevo quantity, `C*(W_i)` the memoryless strong converse
capacity). -/
theorem averaged_capacity {X b : Type} [Fintype b] [DecidableEq b] {K : ℕ}
    (γ : Fin K → ℝ) (hγ : ∀ i, 0 < γ i) (hγ1 : ∑ i, γ i = 1)
    (W : Fin K → X → Matrix b b ℂ) (hW : ∀ i, IsChannel (W i)) :
    averagedSCCap γ W = ⨆ i, memorylessSCCap (W i) ∧
      (⨆ i, memorylessSCCap (W i)) = ⨆ (p : FinDist X) (i : Fin K), holevoChi (W i) p ∧
      (⨆ (p : FinDist X) (i : Fin K), holevoChi (W i) p) = ⨆ i, holevoCap (W i) := by sorry

end SmoothEntropyHT
