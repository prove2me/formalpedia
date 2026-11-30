-- Prove2me | Theorems.hex_d2.hex_8e.Thm_RamanujanLiftTower136_Tower_base_order_residues
-- name    : RamanujanLiftTower136.Tower.base_order_residues
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:48:17.746419+00:00
-- url     : https://prove2.me/theorems/d28e88b3-9062-5adf-ad07-19299b037e66
-- title:
--   (3.10): $\psi(a+bi+cu+dv)$ has even off-diagonal entries iff $b,c\in2\mathbb Z_2$
-- statement:
--   This is the local computation behind the global basis (3.10) of the base Eichler order, $E_0=\mathcal O_F\langle 1,\eta i,\eta u,v\rangle$.
--
--   **Setting.** Let $\psi:D_Q\to M_2(\mathbb Q_2)$ be the splitting (3.8). The completed maximal order is $\mathcal O_Q=\mathbb Z_2\langle1,i,u,v\rangle$, and $(E_0)_Q$ consists of the $x\in\mathcal O_Q$ whose matrix $\psi(x)$ has both off-diagonal entries in $2\mathbb Z_2$ (equation (3.9) with $n=0$).
--
--   **Statement.** For $a,b,c,d\in\mathbb Z_2$, put
--   $$g=\psi(a+bi+cu+dv)=a\,I+b\,\psi(i)+c\,\psi(u)+d\,\psi(v).$$
--   Then
--   $$g_{12}\in2\mathbb Z_2\ \text{ and }\ g_{21}\in2\mathbb Z_2\iff b\in2\mathbb Z_2\ \text{ and }\ c\in2\mathbb Z_2 .$$
--
--   Equivalently, reducing (3.8) modulo $2$, the (upper, lower) off-diagonal residues of $i,u,v$ are $(1,0),(1,1),(0,0)$. So the coefficients of $i$ and $u$ must lie in $Q$, while those of $1$ and $v$ are unrestricted. Since $\eta$ generates $Q$ and is a unit at every other prime, this gives (3.10).
--
--   **Formalization Note** `psi`, `qi`, `qu`, `qv` are the platform definitions; membership in $2\mathbb Z_2$ of a $\mathbb Q_2$-entry is expressed as equality with $2e$ for some $e\in\mathbb Z_2$, matching the platform's level-order condition.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.5, after equation (3.10): 'To check it, reduce equation (3.8) modulo 2. The upper/lower off-diagonal residues of i, u, v are (1, 0), (1, 1), (0, 0). Thus the coefficients of i and u must belong to Q, whereas those of 1, v are unrestricted.'

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem base_order_residues :
    ∀ (a b c d : ℤ_[2]) (g : Matrix (Fin 2) (Fin 2) ℚ_[2]),
      g = (a : ℚ_[2]) • 1 + (b : ℚ_[2]) • psi qi + (c : ℚ_[2]) • psi qu + (d : ℚ_[2]) • psi qv →
      (((∃ e : ℤ_[2], g 0 1 = 2 * e) ∧ (∃ e : ℤ_[2], g 1 0 = 2 * e)) ↔
        ((2 : ℤ_[2]) ∣ b ∧ (2 : ℤ_[2]) ∣ c)) := by sorry
end RamanujanLiftTower136.Tower
