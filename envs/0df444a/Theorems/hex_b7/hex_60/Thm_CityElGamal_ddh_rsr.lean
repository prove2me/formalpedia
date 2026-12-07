-- Prove2me | Theorems.hex_b7.hex_60.Thm_CityElGamal_ddh_rsr
-- name    : CityElGamal.ddh_rsr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:05:49.650487+00:00
-- url     : https://prove2.me/theorems/b76023a9-c089-526f-881d-300d73c1ad57
-- title:
--   Random self-reducibility of DDH in prime-order groups
-- statement:
--   Let $|G|=p$ be prime and $g\in G$. For all $x,y,z\in\mathbb{Z}_p$ and every event $E\subseteq G^3$, with $(u,v,w)$ uniform in $\mathbb{Z}_p^3$,
--   $$\Pr_{u,v,w}\big[\mathsf{ddhRerand}(g^x,g^y,g^z;u,v,w)\in E\big] = \begin{cases}\Pr_{a,b}[(g^a,g^b,g^{ab})\in E] & z=xy,\\ \Pr_{a,b,c}[(g^a,g^b,g^c)\in E] & z\neq xy,\end{cases}$$
--   where $\mathsf{ddhRerand}(X,Y,Z;u,v,w)=(X^wg^u,\;Yg^v,\;Z^wX^{wv}Y^ug^{uv})$. So any DH triple is mapped to a uniform DH triple and any non-DH triple to a uniform triple.
-- source:
--   M. Naor and O. Reingold, Number-theoretic constructions of efficient pseudo-random functions, FOCS 1997 / J. ACM 51(2) 2004, random self-reducibility of DDH; also M. Stadler, Publicly verifiable secret sharing, EUROCRYPT 1996

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

namespace CityElGamal

/-- Random self-reducibility of DDH in a group of prime order: for uniform coins
`(u, v, w)`, `ddhRerand` maps any DH triple `(g^x, g^y, g^(x y))` to a uniform DH triple
and any non-DH triple `(g^x, g^y, g^z)`, `z ≠ x y`, to a uniform triple. -/
theorem ddh_rsr {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G)
    (hp : (Fintype.card G).Prime) (x y z : Zq G) (E : G × G × G → Prop) :
    prob (fun c : Zq G × Zq G × Zq G =>
        E (ddhRerand g (pw g x) (pw g y) (pw g z) c.1 c.2.1 c.2.2)) =
      if z = x * y then
        prob (fun a : Zq G × Zq G => E (pw g a.1, pw g a.2, pw g (a.1 * a.2)))
      else
        prob (fun a : Zq G × Zq G × Zq G => E (pw g a.1, pw g a.2.1, pw g a.2.2)) := by sorry

end CityElGamal
