-- Prove2me | Theorems.hex_c9.hex_a3.Thm_NotMicrocrypt_lemma_5_4
-- name    : NotMicrocrypt.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:29.578357+00:00
-- url     : https://prove2.me/theorems/c9a304fe-3b29-57e5-b95a-525e4306e9fa
-- title:
--   Lemma 5.4 (Accuracy of reference preparation) — $T(\rho^+_{k_0,\zeta},|\psi^+_{k_0}\rangle\langle\psi^+_{k_0}|)\le\zeta$ (abstract form of Step 2)
-- statement:
--   Abstract form of Step 2 (p. 17). Let $\psi$ be normalized on a finite set $X$ with $|X|=D$, and let $\zeta>0$. Let $\tilde a(x)$ satisfy $|\tilde a(x)-\psi(x)|\le\zeta/(16\sqrt D)$, and let $V|x\rangle=e^{-i\arg\tilde a(x)}|x\rangle$, with $\arg0=0$. Let $W$ be any unitary on $X\otimes\mathrm{Anc}$ with $\|W-V\otimes I\|_{op}\le\zeta/2$. Then the reduced state $\rho$ on $X$ of $W(|\psi\rangle|a_0\rangle)$ satisfies
--   $$T(\rho,|\psi^+\rangle\langle\psi^+|)\le\zeta.\qquad(20)$$
--
--   Differences from the source:
--   - reading: "Step 2 prepares a reference ρ+_{k0,ζ}" with T(ρ+_{k0,ζ}, |ψ+_{k0}⟩⟨ψ+_{k0}|) ≤ ζ → for every normalized ψ, amplitude approximations within ζ/(16√D), the phase unitary V = diag(e^{−i arg ã}) and every unitary W with ‖W − V ⊗ I‖_op ≤ ζ/2, the reduced state of W(ψ ⊗ |a₀⟩) is within trace distance ζ of |ψ+⟩⟨ψ+|; reason: Step 2 is a prose procedure; its proof uses exactly these two facts, (21)-(22) and the operator-norm error ζ/2 (pp. 17, 19-20)
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 5.4, p. 19

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma 5.4 (Accuracy of reference preparation)**, arXiv:2609.30253v1, p. 19, in the abstract form
of Step 2 (p. 17): for a normalized `ψ` on a finite set `X` of size `D`, `ζ > 0`, amplitude
approximations `ã(x)` with `|ã(x) − ψ(x)| ≤ ζ/(16√D)`, the diagonal unitary
`V|x⟩ = e^{−i arg ã(x)}|x⟩` (`arg 0 := 0`, Mathlib's `Complex.arg 0 = 0`), and any unitary `W` on
`X ⊗ (ancilla)` implementing `V ⊗ I` to operator-norm error `ζ/2`, the reduced state `ρ` on `X` of
`W(|ψ⟩|a₀⟩)` satisfies `T(ρ, |ψ⁺⟩⟨ψ⁺|) ≤ ζ` (20), `T(ρ, σ) = ½‖ρ − σ‖₁`. -/
theorem lemma_5_4 {X Anc : Type} [Fintype X] [DecidableEq X] [Fintype Anc] [DecidableEq Anc]
    (a₀ : Anc) (ψ : X → ℂ) (hψ : IsUnitVec ψ) (ζ : ℝ) (hζ : 0 < ζ) (at' : X → ℂ)
    (hat : ∀ x, ‖at' x - ψ x‖ ≤ ζ / (16 * Real.sqrt (Fintype.card X)))
    (W : Matrix (X × Anc) (X × Anc) ℂ) (hW : W ∈ Matrix.unitaryGroup (X × Anc) ℂ)
    (hWV : opNorm (W - Matrix.kroneckerMap (· * ·)
      (Matrix.diagonal fun x => Complex.exp (-((Complex.arg (at' x) : ℂ) * Complex.I)))
      (1 : Matrix Anc Anc ℂ)) ≤ ζ / 2) :
    traceDist
      (Matrix.of fun x x' : X => ∑ a : Anc,
        (W *ᵥ fun p : X × Anc => if p.2 = a₀ then ψ p.1 else 0) (x, a) *
          star ((W *ᵥ fun p : X × Anc => if p.2 = a₀ then ψ p.1 else 0) (x', a)))
      (proj (posAmp ψ)) ≤ ζ := by sorry

end NotMicrocrypt
