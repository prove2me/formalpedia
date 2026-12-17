-- Prove2me | Theorems.hex_c0.hex_1e.Thm_FermiLindbladLearn_thresholding_71
-- name    : FermiLindbladLearn.thresholding_71
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:07.206375+00:00
-- url     : https://prove2.me/theorems/c01e6815-0187-555b-ae22-75a859bbc949
-- title:
--   Support recovery by thresholding (71): $\Omega_{\lambda+\gamma}\subseteq\{v:|\hat x_v|>\lambda\}\subseteq\Omega_{\lambda-\gamma}$, exact under a gap
-- statement:
--   For the coefficient vector $x=(h,G)$ (coordinates $h_A$ and $G_{A,B}$ with nonempty support of size at most $k$) and an estimate $\hat x$ with uniform accuracy $\gamma$, write $\Omega_a=\{v:|x_v|>a\}$. For every threshold $\lambda\ge\gamma$, $\Omega_{\lambda+\gamma}\subseteq\{v:|\hat x_v|>\lambda\}\subseteq\Omega_{\lambda-\gamma}$ (71). If every coefficient is zero or has modulus greater than $\lambda+\gamma$, the recovered support is exact: $\{v:|\hat x_v|>\lambda\}=\{v:x_v\ne0\}$.
--
--   Differences from the source:
--   - reading: This follows from the reverse triangle inequality and requires only $\mathcal O_{k,r,\Delta}(m)$ additional operations → no operation-count clause; reason: the brief plans only the inclusions and exact recovery as the item; the operation count is a remark on the cost of a scan
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Support recovery by thresholding (Section 6.4, eq. (71)), p. 22

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Support recovery by thresholding, arXiv:2610.00448v1, Section 6.4, eq. (71), p. 22. For the
coefficient vector `x = (h, G)` (coordinates `v`: `h_A`, `A ∈ hIdx`, and `G_{A,B}`,
`(A,B) ∈ GIdx`) and an estimate `x̂` with uniform accuracy `γ`, write
`Ω_a = {v : |x_v| > a}`. For every threshold `λ ≥ γ`,
`Ω_{λ+γ} ⊆ {v : |x̂_v| > λ} ⊆ Ω_{λ−γ}` (71); and if every coefficient is zero or has modulus greater
than `λ + γ`, the recovered support is exact: `{v : |x̂_v| > λ} = {v : x_v ≠ 0}`. -/
theorem thresholding_71 {m k : ℕ} (x xh : CoeffArray m) (γ lam : ℝ) (hγl : γ ≤ lam)
    (hacc : CoeffClose k γ xh x) :
    let coords : Finset (Lab m ⊕ (Lab m × Lab m)) :=
      (hIdx m k).map Function.Embedding.inl ∪ (GIdx m k).map Function.Embedding.inr
    let val : CoeffArray m → (Lab m ⊕ (Lab m × Lab m)) → ℂ := fun z v =>
      match v with
      | Sum.inl A => z.1 A
      | Sum.inr p => z.2 p.1 p.2
    (coords.filter (fun v => lam + γ < ‖val x v‖) ⊆ coords.filter (fun v => lam < ‖val xh v‖) ∧
      coords.filter (fun v => lam < ‖val xh v‖) ⊆ coords.filter (fun v => lam - γ < ‖val x v‖)) ∧
    ((∀ v ∈ coords, val x v = 0 ∨ lam + γ < ‖val x v‖) →
      coords.filter (fun v => lam < ‖val xh v‖) = coords.filter (fun v => val x v ≠ 0)) := by sorry

end FermiLindbladLearn
