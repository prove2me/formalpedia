-- Prove2me | Theorems.hex_56.hex_df.Thm_SmoothEntropyHT_memoryless_capacity
-- name    : SmoothEntropyHT.memoryless_capacity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:36.624875+00:00
-- url     : https://prove2.me/theorems/56df4f19-78ff-5e8b-95a2-662f0b5d684a
-- title:
--   Sec. V A — memoryless channels: $C(W)=C^*(W)=\chi^*(W)$ (corrected: $P_f(X)$ for the misprinted $M_f(X)$ in (28))
-- statement:
--   For every channel $W:X\to D(H_B)$ ($X$ an arbitrary set) with memoryless extensions $W^{\otimes n}(x_1,\dots,x_n)=W(x_1)\otimes\dots\otimes W(x_n)$ (40), the capacity $C(W)$ (the supremum of the rates $\liminf_n\frac1n\log M_n$ of code sequences with average error $\to0$) and the strong converse capacity $C^*(W)$ (the infimum of the $R$ such that every code sequence of rate $\ge R$ has average error $\to1$) both equal the Holevo capacity:
--   $$C(W)=C^*(W)=\chi^*(W)=\sup_{p\in P_f(X)}D(\rho_{XB}(p)\|\rho_X(p)\otimes\rho_B(p))\qquad(41).$$
--
--   Differences from the source:
--   - correction: chi*(W) = sup over p in M_f(X) (Eq. (28)) → sup over p in P_f(X) (FinDist X); reason: M_f(X) is defined nowhere; (25), which (28) specializes, and the proof (p. 14, 'Taking the supremum over p in P_f(X)') use P_f(X)
--   - encoding: code sequences {C^(n)}, n = 1, 2, ... → CodeSeq: C k is the code for n = k + 1 uses, rate liminf log M_{k+1} / (k + 1); reason: the same sequences and rates
--   - encoding: C = sup of achievable rates; C* = inf of R such that ... → sSup of achievable EReal rates; sInf over real R, both in EReal; reason: no junk value of R's sSup/sInf; empty X gives -inf on every side
--   - encoding: the classical register H_X with orthonormal basis {|x>}, x in X → the span of |x> for x in the support of p; reason: the vectors with p(x) = 0 do not enter rho_XB(p), and the divergences do not depend on the embedding
--   - encoding: codes with M in N → codes with 1 ≤ M; reason: M = 0 messages is not a code (p_e would divide by 0)
--   - encoding: capacities and Holevo quantities with values in [-inf, +inf] (log 0 = -inf, +inf off support) → capacities and Holevo quantities valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Memoryless channels: C(W) = C*(W) = χ*(W) (Sec. V A, Eqs. (41)-(45)), p. 14

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Sec. V A, Eqs. (41)–(45), p. 14: for every channel `W : X → D(H_B)` (`X` arbitrary) with
memoryless extensions `W^{⊗n}(x₁, …, xₙ) = W(x₁) ⊗ … ⊗ W(xₙ)`, the capacity and the strong converse
capacity both equal the Holevo capacity:
`C(W) = C*(W) = χ*(W) = sup_{p ∈ P_f(X)} D(ρ_{XB}(p) ‖ ρ_X(p) ⊗ ρ_B(p))`. -/
theorem memoryless_capacity {X b : Type} [Fintype b] [DecidableEq b]
    (W : X → Matrix b b ℂ) (hW : IsChannel W) :
    memorylessCap W = holevoCap W ∧ memorylessSCCap W = holevoCap W := by sorry

end SmoothEntropyHT
