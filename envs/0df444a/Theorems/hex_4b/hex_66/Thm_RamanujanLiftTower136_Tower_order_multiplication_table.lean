-- Prove2me | Theorems.hex_4b.hex_66.Thm_RamanujanLiftTower136_Tower_order_multiplication_table
-- name    : RamanujanLiftTower136.Tower.order_multiplication_table
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:17:36.838062+00:00
-- url     : https://prove2.me/theorems/4b66d401-a4ec-588b-a578-1e6274d16c36
-- title:
--   Prop 3.1: multiplication table of $\mathcal O=\mathcal O_F\langle1,i,u,v\rangle$ and trace pairing with $\det=-1$
-- statement:
--   This is the finite computation at the start of the proof of Proposition 3.1: the explicit lattice $\mathcal O=\mathcal O_F\langle1,i,u,v\rangle$ is closed under multiplication, and its trace pairing has unit determinant.
--
--   **Setting.** $F=\mathbb Q(r)$ with $r=\sqrt{17}$, and $D=(-1,-3)_F$ with $i^2=-1$, $j^2=-3$, $ij=-ji=k$. Put
--   $$u=\frac{1+j}2,\qquad v=\frac{i-r}2+\frac{k+rj}6 .$$
--
--   **Statement.**
--
--   1. **Multiplication table.** In $D$,
--   $$i^2=-1,\qquad u^2=u-1,\qquad v^2=-6-rv,$$
--   $$iu=2r-i-ru+3v,\qquad ui=-2r+2i+ru-3v,$$
--   $$iv=11-ri-6u+rv,\qquad vi=-12+6u-rv,$$
--   $$uv=-r+i-v,\qquad vu=r-i-ru+2v .$$
--   Every coefficient lies in $\mathcal O_F=\mathbb Z[\omega]$, so the $\mathcal O_F$-lattice $\mathcal O$ is an order.
--
--   2. **Trace pairing.** For the basis $b=(1,i,u,v)$,
--   $$\big(\operatorname{trd}(b_sb_t)\big)_{s,t}=\begin{pmatrix}2&0&1&-r\\0&-2&0&-1\\1&0&-1&-r\\-r&-1&-r&5\end{pmatrix},\qquad \det=-1 .$$
--   Hence the trace-discriminant ideal is the unit ideal, which is the source of maximality of $\mathcal O$ and of the absence of finite ramified primes.
--
--   **Formalization Note** `qi`, `qu`, `qv`, `scalar`, `trd`, `orderBasis` are the platform definitions; scalars $c\in F$ appear as `scalar c` in $D$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.4, proof of Proposition 3.1: 'direct multiplication in D, using r^2 = 17, gives i^2 = −1, u^2 = u − 1, v^2 = −6 − rv, iu = 2r − i − ru + 3v, ui = −2r + 2i + ru − 3v, iv = 11 − ri − 6u + rv, vi = −12 + 6u − rv, uv = −r + i − v, vu = r − i − ru + 2v' and the trace pairing matrix (trd(b_s b_t)) with det = −1; following [KV26a, §4.2, §4.4]

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower
theorem order_multiplication_table :
    qi * qi = -1 ∧ qu * qu = qu - 1 ∧ qv * qv = -6 - scalar r * qv ∧
    qi * qu = scalar (2 * r) - qi - scalar r * qu + 3 * qv ∧
    qu * qi = -scalar (2 * r) + 2 * qi + scalar r * qu - 3 * qv ∧
    qi * qv = 11 - scalar r * qi - 6 * qu + scalar r * qv ∧
    qv * qi = -12 + 6 * qu - scalar r * qv ∧
    qu * qv = -scalar r + qi - qv ∧
    qv * qu = scalar r - qi - scalar r * qu + 2 * qv ∧
    Matrix.of (fun s t => trd (orderBasis s * orderBasis t)) =
      !![2, 0, 1, -r; 0, -2, 0, -1; 1, 0, -1, -r; -r, -1, -r, 5] ∧
    Matrix.det (!![2, 0, 1, -r; 0, -2, 0, -1; 1, 0, -1, -r; -r, -1, -r, 5] :
      Matrix (Fin 4) (Fin 4) F) = -1 := by sorry
end RamanujanLiftTower136.Tower
