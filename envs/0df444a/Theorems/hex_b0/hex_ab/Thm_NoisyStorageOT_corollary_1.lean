-- Prove2me | Theorems.hex_b0.hex_ab.Thm_NoisyStorageOT_corollary_1
-- name    : NoisyStorageOT.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:15.141334+00:00
-- url     : https://prove2.me/theorems/b0abc8df-a3c8-568f-9805-dbc796799a79
-- title:
--   Corollary 1: the outcome-$k$ trace-norm term of (B1) is invariant under $\sigma_{x,b}\mapsto g\sigma_{x,b}g^\dagger$, $g\in G$
-- statement:
--   Let $r\in[0,1]$, let $F$ be a qubit operator (a measurement operator $F_k$), $b\in\{+,\times\}$ and $g\in G=\{I,X,Z,XZ\}$. Then
--   $$\|\mathcal N_r(F(\sigma_{0,b}-\sigma_{1,b})F^\dagger)\|_{tr}=\|\mathcal N_r(F(g\sigma_{0,b}g^\dagger-g\sigma_{1,b}g^\dagger)F^\dagger)\|_{tr}.$$
--   Where $p_{k|0b},p_{k|1b}>0$, the two sides are $2p_{k|b}$ times the two sides of Corollary 1 as printed, because $p_{x|kb}=p_{k|xb}/(2p_{k|b})$.
--
--   Differences from the source:
--   - reading: $\|p_{0|kb}\mathcal N(F_k\sigma_{0,b}F_k^\dagger/p_{k|0b})-p_{1|kb}\mathcal N(F_k\sigma_{1,b}F_k^\dagger/p_{k|1b})\|_{tr}$ and the same with $g\sigma_{x,b}g^\dagger$ → $\|\mathcal N(F(\sigma_{0,b}-\sigma_{1,b})F^\dagger)\|_{tr}$ and the same with $g\sigma_{x,b}g^\dagger$; reason: with $p_{x|kb}=p_{k|xb}/(2p_{k|b})$ and linearity of $\mathcal N$, each printed side equals the unnormalized one divided by $2p_{k|b}$; the unnormalized form also covers outcomes of probability $0$, where the printed fractions are undefined (with Lean's $x/0=0$ the printed form would be false, e.g. $F=|0\rangle\langle0|$, $b=+$, $g=X$)
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
--   - generalization: the operators $F_k$ of a measurement $\{F_k\}$ → every qubit operator $F$; reason: both sides scale by $|c|^2$ under $F\mapsto cF$ and every $F\ne0$ is a positive multiple of a measurement operator, so the extra instances are rescaled source instances ($F=0$ gives $0=0$)
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Corollary 1

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
import Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB

/-!
# NoisyStorageOT.corollary_1

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Corollary 1 (Appendix B, p. 11).

"Corollary 1 For all `k` we have for all `b ∈ {+,×}` and `g ∈ G` that
`‖p_{0|kb} N(F_k σ_{0,b} F_k†/p_{k|0b}) − p_{1|kb} N(F_k σ_{1,b} F_k†/p_{k|1b})‖_tr
= ‖p_{0|kb} N(F_k g σ_{0,b} g† F_k†/p_{k|0b}) − p_{1|kb} N(F_k g σ_{1,b} g† F_k†/p_{k|1b})‖_tr`."

With `p_{x|kb} = p_{k|xb}/(2 p_{k|b})` (uniform bit) and linearity of `N`, each side is
`‖N(F_k(σ_{0,b} − σ_{1,b})F_k†)‖_tr / (2 p_{k|b})`, resp. with `g(σ_{0,b} − σ_{1,b})g†`; the statement is
the equality of the unnormalized norms, which also covers outcomes of probability `0`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem corollary_1 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (F : Matrix (Fin 2) (Fin 2) ℂ)
    (b : Basis) (j : Fin 4) :
    WildeQIT.traceNorm (depol r (F * (bb84 false b - bb84 true b) * Fᴴ)) =
      WildeQIT.traceNorm (depol r (F * (pauliG j * bb84 false b * (pauliG j)ᴴ -
        pauliG j * bb84 true b * (pauliG j)ᴴ) * Fᴴ)) := by sorry

end NoisyStorageOT
