-- Prove2me | Theorems.hex_a7.hex_77.Thm_CityOT_egl_sender
-- name    : CityOT.egl_sender
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:01.140817+00:00
-- url     : https://prove2.me/theorems/a7770902-34a8-5d47-84d7-2e86ff3fcdd7
-- title:
--   EGL sender privacy from a hardcore predicate
-- statement:
--   Let $P$ be a trapdoor permutation family on a finite nonempty set $X$ with correct inversion and predicate $h$. The hardcore advantage of an adversary $B$ is $\mathrm{Adv}^{\mathrm{hc}}_P(B)=|\Pr[B(k,f_k(w))=h_k(w)]-\tfrac12|$ for $k$ from key generation and uniform $w\in X$.
--
--   Fix the receiver's choice $\sigma$ and the chosen bit $b=b_\sigma$. The receiver's view is $(k,x,y',c_0,c_1)$. For a distinguisher $D$, let $\mathrm{Adv}^{\mathrm{egl}}_{P,\sigma,b}(D)$ be its advantage in telling whether the other bit $b_{1-\sigma}$ is $0$ or $1$ from this view. Then, for the fixed reduction `eglRed` (which samples $x$ and a bit $c$, places the challenge as $y_{1-\sigma}$, sets $c_\sigma=b\oplus h_k(x)$ and $c_{1-\sigma}=c$, and outputs $c\oplus D(\mathrm{view})$; it never uses the trapdoor),
--   $$\mathrm{Adv}^{\mathrm{egl}}_{P,\sigma,b}(D)=2\cdot\mathrm{Adv}^{\mathrm{hc}}_P(\mathrm{eglRed}(P,\sigma,b,D)).$$
-- source:
--   Even–Goldreich–Lempel 1985, https://doi.org/10.1145/3812.3818; Goldreich, Foundations of Cryptography Vol. 2, §7.3.2, Construction 7.3.6 and Proposition 7.3.7

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **EGL sender privacy from a hardcore predicate.** If the trapdoor permutation inverts
correctly, then for every choice `σ`, chosen bit `b` and distinguisher `D`, the advantage of
`D` in telling the other bit from the honest receiver's view is exactly twice the hardcore
advantage of the fixed reduction `eglRed P σ b D`. -/
theorem egl_sender {X : Type} [Fintype X] [Nonempty X] (P : TDP X) (hP : P.Correct)
    (σ b : Bool) (D : Dist (P.K × X × X × Bool × Bool)) :
    advEGL P σ b D = 2 * advHC P (eglRed P σ b D) := by sorry

end CityOT
