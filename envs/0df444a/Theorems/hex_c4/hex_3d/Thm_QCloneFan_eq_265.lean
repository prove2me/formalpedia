-- Prove2me | Theorems.hex_c4.hex_3d.Thm_QCloneFan_eq_265
-- name    : QCloneFan.eq_265
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:58.856238+00:00
-- url     : https://prove2.me/theorems/c43d7225-b2a0-5bc8-af12-4784d4979829
-- title:
--   Eqs. (263)-(267) — qudit teleportation identity (265) and the recovery U_mn (267)
-- statement:
--   For `d ≥ 2`, a unit `|ψ⟩ = Σ_k α_k|k⟩_A` (263) and `|ξ⟩ = d^{-1/2}Σ_j|j⟩_P|j⟩_B` (264): (265) `|ψ⟩_A|ξ⟩_{PB} = (1/d)Σ_{m,n}|Φ_{mn}⟩_{AP} ⊗ Σ_k e^{−2πink/d} α_k|k+m⟩_B` with `|Φ_{mn}⟩ = d^{-1/2}Σ_k e^{2πink/d}|k⟩|k+m⟩` (266); and `U_{mn} = Σ_j e^{2πijn/d}|j⟩⟨j+m|` (267) maps Bob's state for outcome `(m, n)` back to `|ψ⟩`. Registers `((A, P), B)`.
--
--   Differences from the source:
--   - encoding: qudits A, P, B → vectors on (Fin d × Fin d) × Fin d; reason: register order ((A, P), B)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VII.A, Eqs. (263)-(267), p. 60

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VII.A, Eqs. (263)-(267)** (arXiv:1301.2956v4, p. 60; qudit teleportation). For `d ≥ 2`, a
unit `|ψ⟩ = Σ_k α_k|k⟩_A` (263) and `|ξ⟩ = d^{-1/2}Σ_j|j⟩_P|j⟩_B` (264):
(265) `|ψ⟩_A|ξ⟩_{PB} = (1/d)Σ_{m,n}|Φ_{mn}⟩_{AP} ⊗ Σ_k e^{−2πink/d} α_k|k+m⟩_B` with
`|Φ_{mn}⟩ = d^{-1/2}Σ_k e^{2πink/d}|k⟩|k+m⟩` (266); and `U_{mn} = Σ_j e^{2πijn/d}|j⟩⟨j+m|` (267)
maps Bob's state for outcome `(m, n)` back to `|ψ⟩`. Registers `((A, P), B)`. -/
theorem eq_265 (d : ℕ) (hd : 2 ≤ d) (α : Fin d → ℂ) (hα : IsUnitVec α) :
    haveI : NeZero d := ⟨by omega⟩
    let ξ := bell d 0 0
    let lhs : (Fin d × Fin d) × Fin d → ℂ := fun p => α p.1.1 * ξ (p.1.2, p.2)
    let bob : Fin d → Fin d → Fin d → ℂ := fun m n x =>
      ∑ k : Fin d, omega d ^ (-((n : ℤ) * (k : ℤ))) * α k * (if x = k + m then 1 else 0)
    let Urec : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun m n =>
      Matrix.of fun i j => if j = i + m then omega d ^ ((i : ℕ) * (n : ℕ)) else 0
    lhs = (fun p => (1 / d : ℂ) * ∑ m : Fin d, ∑ n : Fin d, bell d m n p.1 * bob m n p.2) ∧
    ∀ m n : Fin d, Urec m n *ᵥ bob m n = α := by sorry

end QCloneFan
