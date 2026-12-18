-- Prove2me | Theorems.hex_ad.hex_44.Thm_FermiLindbladLearn_lemma_4_2
-- name    : FermiLindbladLearn.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:28.233254+00:00
-- url     : https://prove2.me/theorems/ad442a4c-a932-56f2-a5be-0789e18b9125
-- title:
--   Lemma 4.2 — Majorana completeness (26)–(27)
-- statement:
--   With $d=2^m$ and $\Gamma_A$ the Majorana monomials (4): (26) for all matrix indices $p,q,r,s$, $\sum_{A\subseteq[2m]}(\Gamma_A)_{pq}(\Gamma_A)_{rs}=d\,\delta_{ps}\delta_{qr}$; (27) for all $d\times d$ matrices $X,Y,Z,W$, $\sum_{C,D\subseteq[2m]}\mathrm{tr}[\Gamma_CX\Gamma_DY]\,\mathrm{tr}[\Gamma_CZ\Gamma_DW]=d^2\,\mathrm{tr}[XW]\,\mathrm{tr}[YZ]$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 4.2, p. 9

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma 4.2 (Majorana completeness), arXiv:2610.00448v1, p. 9. With `d = 2^m`: (26) for all
matrix indices `p, q, r, s`, `Σ_{A ⊆ [2m]} (Γ_A)_{pq} (Γ_A)_{rs} = d δ_{ps} δ_{qr}`; (27) for all
`d × d` matrices `X, Y, Z, W`,
`Σ_{C,D ⊆ [2m]} tr[Γ_C X Γ_D Y] tr[Γ_C Z Γ_D W] = d² tr[XW] tr[YZ]`. -/
theorem lemma_4_2 (m : ℕ) (hm : 1 ≤ m) :
    (∀ p q r s : Fock m, ∑ A : Lab m, Gam m A p q * Gam m A r s =
      (2 : ℂ) ^ m * (if p = s then 1 else 0) * (if q = r then 1 else 0)) ∧
    ∀ X Y Z W : MOp m, ∑ C : Lab m, ∑ D : Lab m,
      (Gam m C * X * Gam m D * Y).trace * (Gam m C * Z * Gam m D * W).trace =
        ((2 : ℂ) ^ m) ^ 2 * (X * W).trace * (Y * Z).trace := by sorry

end FermiLindbladLearn
