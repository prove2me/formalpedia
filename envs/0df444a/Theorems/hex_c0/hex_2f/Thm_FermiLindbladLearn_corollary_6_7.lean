-- Prove2me | Theorems.hex_c0.hex_2f.Thm_FermiLindbladLearn_corollary_6_7
-- name    : FermiLindbladLearn.corollary_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:43.887533+00:00
-- url     : https://prove2.me/theorems/c02f4cfc-9084-5be8-bde7-a82544ba9a37
-- title:
--   Corollary 6.7 — matching geometric diamond lower bound $N\ge m^2/(4096t_{\max}^2\varepsilon_\diamond^2)$
-- statement:
--   Let $\bar\alpha,t_{\max}>0$ and $0<\varepsilon_\diamond\le\bar\alpha m/64$. There is a family of even, number-conserving, geometrically one-local Hamiltonian generators of weighted strength at most $\bar\alpha$ for which diamond recovery to error $\varepsilon_\diamond$, with success probability at least $2/3$ for every member, requires $N\ge m^2/(4096t_{\max}^2\varepsilon_\diamond^2)$ samples and worst-case total evolution time at least $m^2/(4096t_{\max}\varepsilon_\diamond^2)$, even for adaptive protocols with arbitrary fresh system–reference inputs and joint measurements and evolution time at most $t_{\max}$ per sample.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: even, number-conserving, geometrically one-local Hamiltonian generators of weighted strength at most $\bar\alpha$ → $\mathcal L=-i[H,\cdot]$ with $H$ Hermitian, even, $[H,N]=0$, and a witness decomposition with only single-mode terms, no Kossakowski blocks, and $\alpha\le\bar\alpha$; reason: the paper's description, clause by clause; single-mode terms have diameter $0$ in every graph
--   - encoding: protocols with at most $N$ samples → a `FreshProtocol` with exactly $N$ samples (zero-time padding); reason: the padding is the paper's own
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Corollary 6.7, p. 23

import Mathlib
import Definitions.hex_bd.hex_a1.Def_FermiLindbladLearn_LowerBound
import Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 6.7 (Matching geometric diamond lower bound), arXiv:2610.00448v1, p. 23. Let
`ᾱ, t_max > 0` and `0 < ε_◇ ≤ ᾱm/64`. There is a family of even, number-conserving, geometrically
one-local Hamiltonian generators `L = −i[H, ·]` (a decomposition into single-mode Hamiltonian
terms) of weighted strength at most `ᾱ` for which every adaptive protocol of Appendix E (arbitrary
fresh system–reference inputs, joint measurements, evolution time at most `t_max` per sample)
recovering the generator to diamond error `ε_◇` with success probability at least `2/3` for every
member requires `N ≥ m²/(4096 t_max² ε_◇²)` samples and worst-case total evolution time at least
`m²/(4096 t_max ε_◇²)`. -/
theorem corollary_6_7 (m : ℕ) (hm : 1 ≤ m) (abar tmax εd : ℝ) (habar : 0 < abar)
    (htmax : 0 < tmax) (hεd : 0 < εd) (hεdle : εd ≤ abar * m / 64) :
    ∃ F : Finset (SOp m), F.Nonempty ∧
      (∀ L ∈ F, ∃ H : MOp m, L = hamSuper H ∧ H.IsHermitian ∧ IsEven H ∧
        H * numberOp m = numberOp m * H ∧
        ∃ D : Decomp m, gen D = L ∧ IsWitness 1 D ∧ StrengthLE D abar ∧
          (∀ e, D.term e ≠ 0 → e.card = 1) ∧ (∀ e, (D e).K = 0)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (p : FreshProtocol m Ω), p.Admissible tmax →
        ∀ est : List Ω → SOp m, SupEstMeasurable est →
        (∀ L ∈ F, 2 / 3 ≤ freshProb p L (fun h => decide (diamond (est h - L) ≤ εd))) →
        (m : ℝ) ^ 2 / (4096 * tmax ^ 2 * εd ^ 2) ≤ (p.N : ℝ) ∧
          (m : ℝ) ^ 2 / (4096 * tmax * εd ^ 2) ≤ Tmaxevol p := by sorry

end FermiLindbladLearn
