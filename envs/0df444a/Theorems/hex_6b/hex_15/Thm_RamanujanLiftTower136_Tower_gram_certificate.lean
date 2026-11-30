-- Prove2me | Theorems.hex_6b.hex_15.Thm_RamanujanLiftTower136_Tower_gram_certificate
-- name    : RamanujanLiftTower136.Tower.gram_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:01:03.220369+00:00
-- url     : https://prove2.me/theorems/6b1567c4-b052-5a3c-bec3-bdb434d428d9
-- title:
--   Gram certificate (§7.3): $\mathrm{Tr}\,\mathrm{nrd}=\frac12m^{\mathsf T}Hm$, $\mathrm{diag}(M^{-1})=\frac1{17}(828,\dots,24)$
-- statement:
--   This is the exact certificate of Section 7.3 for the norm-enumeration bound.
--
--   **Setting.** Let $x=\sum_{s=1}^8 m_sB_s$ with $m\in\mathbb Z^8$, in the fixed $\mathbb Z$-basis (7.3)
--   $$B=(1,\ \omega,\ \eta i,\ \omega\eta i,\ \eta u,\ \omega\eta u,\ v,\ \omega v)$$
--   of the order. Let
--   $$H=\begin{pmatrix}4&2&0&0&5&11&0&-17\\2&18&0&0&11&31&-17&-17\\0&0&42&106&0&0&5&11\\0&0&106&274&0&0&11&31\\5&11&0&0&42&106&0&0\\11&31&0&0&106&274&0&0\\0&-17&5&11&0&0&24&12\\-17&-17&11&31&0&0&12&108\end{pmatrix},$$
--   and let $M=H/2$.
--
--   **Statement.**
--
--   1. **Gram identity.** $\operatorname{Tr}_{F/\mathbb Q}\operatorname{nrd}(x)=\tfrac12\,m^{\mathsf T}Hm=m^{\mathsf T}Mm$.
--
--   2. **Positive definiteness.** If $m\neq0$, then $\operatorname{Tr}_{F/\mathbb Q}\operatorname{nrd}(x)>0$.
--
--   3. **Sharp coordinate bounds.** The diagonal of $M^{-1}=2H^{-1}$ is
--   $$\tfrac1{17}(828,184,137,21,822,126,108,24),$$
--   and for every coordinate $s$,
--   $$m_s^2\le (M^{-1})_{ss}\,\operatorname{Tr}_{F/\mathbb Q}\operatorname{nrd}(x).$$
--   This is the Cauchy–Schwarz step of (7.4) with the exact constants. Since $\frac{828}{17}\cdot2\sqrt{17}<441$, it makes the search box $|m_s|\le\lceil21p^{1/4}\rceil$ of (7.5) rigorous.
--
--   **Formalization Note** $\operatorname{Tr}_{F/\mathbb Q}(a)=2\,\mathrm{re}(a)$ for $a\in F=\mathbb Q(\sqrt{17})$, represented as `QuadraticAlgebra ℚ 17 0`. `fromCoordinates`, `nrd` and the basis are the platform definitions.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.3 'An exact certificate for the norm-enumeration bound' (matrix H, 'Tr nrd(x) = 1/2 m^T H m. The diagonal entries of M^{-1} = 2H^{-1} are 1/17(828, 184, 137, 21, 822, 126, 108, 24). The form is positive definite ...'), together with (7.3)-(7.4)

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower
theorem gram_certificate :
    (∀ m : Fin 8 → ℤ, 2 * (nrd (fromCoordinates m)).re = (1 / 2 : ℚ) * ∑ s, ∑ t, (m s : ℚ) *
      ((!![4, 2, 0, 0, 5, 11, 0, -17; 2, 18, 0, 0, 11, 31, -17, -17; 0, 0, 42, 106, 0, 0, 5, 11; 0, 0, 106, 274, 0, 0, 11, 31; 5, 11, 0, 0, 42, 106, 0, 0; 11, 31, 0, 0, 106, 274, 0, 0; 0, -17, 5, 11, 0, 0, 24, 12; -17, -17, 11, 31, 0, 0, 12, 108] : Matrix (Fin 8) (Fin 8) ℚ) s t) * m t) ∧
    (∀ m : Fin 8 → ℤ, m ≠ 0 → 0 < 2 * (nrd (fromCoordinates m)).re) ∧
    (∀ (m : Fin 8 → ℤ) (s : Fin 8),
      (m s : ℚ) ^ 2 ≤ (![828/17, 184/17, 137/17, 21/17, 822/17, 126/17, 108/17, 24/17] : Fin 8 → ℚ) s * (2 * (nrd (fromCoordinates m)).re)) := by sorry
end RamanujanLiftTower136.Tower
