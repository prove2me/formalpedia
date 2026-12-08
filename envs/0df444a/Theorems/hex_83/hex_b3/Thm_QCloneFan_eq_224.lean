-- Prove2me | Theorems.hex_83.hex_b3.Thm_QCloneFan_eq_224
-- name    : QCloneFan.eq_224
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:25.796319+00:00
-- url     : https://prove2.me/theorems/83b31e78-27b8-5748-9320-0389d313862d
-- title:
--   Eqs. (222)-(224) — Cerf's MUB cloner in Eve's frame, ρ_E = Σ|b|² UψψU† (corrected: Bell label B_{m,−n})
-- statement:
--   For prime `d`, amplitudes `a_{m,n}` with `Σ|a_{m,n}|² = 1` and every unit `ψ`, with `U_{m,n} = Σ_k e^{2πikn/d}|k+m⟩⟨k|` (215), `|B_{m,n}⟩ = d^{-1/2}Σ_k e^{2πikn/d}|k⟩|k+m⟩` (214) and `b_{m,n} = (1/d)Σ_{m′,n′} e^{2πi(nm′−mn′)/d} a_{m′,n′}` (223): (222) `Σ a_{m,n} U_{m,n}|ψ⟩_B|B_{m,−n}⟩_{EE′} = Σ b_{m,n}|B_{m,−n}⟩_{BE′} ⊗ U_{m,n}|ψ⟩_E` (the printed label `Φ_{−m,n}` corrected to `B_{m,−n}`), `Σ|b|² = 1`, (224) `ρ_E = Σ|b_{m,n}|² U_{m,n}|ψ⟩⟨ψ|U†_{m,n}` and (216) `ρ_B = Σ|a_{m,n}|² U_{m,n}|ψ⟩⟨ψ|U†_{m,n}`. Registers `(B, (E, E′))`.
--
--   Differences from the source:
--   - correction: (222) … = Σ b_{m,n}|Φ_{−m,n}⟩_{BE′} ⊗ U_{m,n}|ψ⟩_E → Σ b_{m,n}|B_{m,−n}⟩_{BE′} ⊗ U_{m,n}|ψ⟩_E; reason: with the Bell states (214) and U of (215) the printed label fails for d ≥ 3 (numerical check d = 3, 5) and holds with B_{m,−n}, the label of (213); for d = 2 the two labels coincide; (224) and (216) are unaffected
--   - encoding: qudits B, E, E′ → vectors on Fin d × (Fin d × Fin d); reason: register order (B, (E, E′))
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.I, Eqs. (222)-(224), p. 50

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.I, Eqs. (213)-(224)** (arXiv:1301.2956v4, pp. 49-50; Cerf's cloner), corrected Bell
label. For prime `d`, amplitudes `a_{m,n}` with `Σ|a_{m,n}|² = 1` and every unit `ψ`, with
`U_{m,n} = Σ_k e^{2πikn/d}|k+m⟩⟨k|` (215), `|B_{m,n}⟩ = d^{-1/2}Σ_k e^{2πikn/d}|k⟩|k+m⟩` (214) and
`b_{m,n} = (1/d)Σ_{m′,n′} e^{2πi(nm′−mn′)/d} a_{m′,n′}` (223):
(222) `Σ a_{m,n} U_{m,n}|ψ⟩_B|B_{m,−n}⟩_{EE′} = Σ b_{m,n}|B_{m,−n}⟩_{BE′} ⊗ U_{m,n}|ψ⟩_E` (the printed
label `Φ_{−m,n}` corrected to `B_{m,−n}`), `Σ|b|² = 1`, (224)
`ρ_E = Σ|b_{m,n}|² U_{m,n}|ψ⟩⟨ψ|U†_{m,n}` and (216) `ρ_B = Σ|a_{m,n}|² U_{m,n}|ψ⟩⟨ψ|U†_{m,n}`.
Registers `(B, (E, E′))`. -/
theorem eq_224 (d : ℕ) (hd : d.Prime) (a : Fin d → Fin d → ℂ) (ha : ∑ m, ∑ n, ‖a m n‖ ^ 2 = 1)
    (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    haveI : NeZero d := ⟨hd.ne_zero⟩
    let U := gpauli d
    let b : Fin d → Fin d → ℂ := fun m n => (1 / d : ℂ) * ∑ m' : Fin d, ∑ n' : Fin d,
      omega d ^ ((n : ℤ) * (m' : ℤ) - (m : ℤ) * (n' : ℤ)) * a m' n'
    let lhs : Fin d × (Fin d × Fin d) → ℂ := fun p =>
      ∑ m : Fin d, ∑ n : Fin d, a m n * (U m n *ᵥ ψ) p.1 * bell d m (-n) p.2
    let rhs : Fin d × (Fin d × Fin d) → ℂ := fun p =>
      ∑ m : Fin d, ∑ n : Fin d, b m n * bell d m (-n) (p.1, p.2.2) * (U m n *ᵥ ψ) p.2.1
    let ρE : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun x y =>
      ∑ u : Fin d, ∑ e' : Fin d, lhs (u, (x, e')) * conj (lhs (u, (y, e')))
    lhs = rhs ∧ ∑ m, ∑ n, ‖b m n‖ ^ 2 = 1 ∧
    ρE = ∑ m, ∑ n, ((‖b m n‖ ^ 2 : ℝ) : ℂ) • (U m n * ketbra ψ ψ * (U m n)ᴴ) ∧
    QAlgorithms.traceRight (ketbra lhs lhs) =
      ∑ m, ∑ n, ((‖a m n‖ ^ 2 : ℝ) : ℂ) • (U m n * ketbra ψ ψ * (U m n)ᴴ) := by sorry

end QCloneFan
