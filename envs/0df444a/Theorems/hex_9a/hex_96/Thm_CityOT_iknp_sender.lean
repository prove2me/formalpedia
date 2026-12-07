-- Prove2me | Theorems.hex_9a.hex_96.Thm_CityOT_iknp_sender
-- name    : CityOT.iknp_sender
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:04.090091+00:00
-- url     : https://prove2.me/theorems/9a968478-4b49-5bac-b46e-cc54e7f74ebe
-- title:
--   IKNP sender privacy from correlation robustness
-- statement:
--   Let $H:[m]\times\{0,1\}^k\to\{0,1\}^\ell$ be any function. Its correlation-robustness advantage against $A$ is
--   $$\mathrm{Adv}^{\mathrm{cr}}_H(A)=\left|\Pr[A(t,(H(j,t_j\oplus s))_j)=1]-\Pr[A(t,u)=1]\right|$$
--   for uniform $t\in(\{0,1\}^k)^m$, $s\in\{0,1\}^k$, $u\in(\{0,1\}^\ell)^m$.
--
--   With ideal base OTs, the receiver's real view in IKNP is $(T,y)$. The simulator, given only $r$ and the chosen messages $x_{j,r_j}$, outputs a uniform $T$, $y_{j,r_j}=x_{j,r_j}\oplus H(j,t_j)$ and uniform $y_{j,1-r_j}$. For every distinguisher $D$, its advantage in telling the real view from the simulated one equals exactly $\mathrm{Adv}^{\mathrm{cr}}_H(\mathrm{ikRed}(H,x,r,D))$, where the fixed reduction `ikRed` runs $D$ on $T=t$, $y_{j,r_j}=x_{j,r_j}\oplus H(j,t_j)$ and $y_{j,1-r_j}=x_{j,1-r_j}\oplus u_j$.
-- source:
--   Ishai–Kilian–Nissim–Petrank, Extending Oblivious Transfers Efficiently, CRYPTO 2003, https://doi.org/10.1007/978-3-540-45146-4_9, Fig. 1 and Theorem 1 (semi-honest)

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **IKNP sender privacy from correlation robustness.** With ideal base OTs, for every hash
`H`, inputs `x`, `r` and distinguisher `D`, the advantage of `D` in telling the receiver's real
view from the simulator's output on `(r, (x j r_j)_j)` equals the correlation-robustness
advantage of the fixed reduction `ikRed H x r D`. -/
theorem iknp_sender {k m ℓ : ℕ} (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ)
    (r : Fin m → Bool) (D : Dist ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ))) :
    advIKNP H x r D = advCR H (ikRed H x r D) := by sorry

end CityOT
