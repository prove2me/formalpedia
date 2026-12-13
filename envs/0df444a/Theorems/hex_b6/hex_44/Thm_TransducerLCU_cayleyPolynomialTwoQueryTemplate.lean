-- Prove2me | Theorems.hex_b6.hex_44.Thm_TransducerLCU_cayleyPolynomialTwoQueryTemplate
-- name    : TransducerLCU.cayleyPolynomialTwoQueryTemplate
-- status  : Open
-- author  : @Yuxin
-- created : 2026-12-13T14:25:27.383197+00:00
-- url     : https://prove2.me/theorems/b644edc1-1ff1-5f20-a818-b6d3e1a247d6
-- title:
--   Composed transducer for an odd polynomial of the Cayley signal
-- statement:
--   Let a Cayley transducer be given as a fixed-gate sandwich around one shared oracle call. Assume its catalyst norm squared and private resolvent norm are bounded by $w$ and $K$, respectively. For any odd real polynomial $p$ bounded by $1/2$ on $[-1,1]$, there is a uniform transducer with a public unitary whose distinguished block is
--   $$
--   p\!\left(\frac{V^\dagger-V}{2i}\right),\qquad V=\operatorname{Cay}(Y).
--   $$
--   The new transducer has private resolvent norm bounded by $K+O(\max(1,\deg p)(1+w))$ and admits a fixed-gate sandwich with one forward and one adjoint controlled call to the original oracle. The layout and phases can be chosen before the hidden oracle is specified.
-- source:
--   Auxiliary statement for arXiv:2609.40073v1, Sections 3 and 4.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix Polynomial TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.cayleyPolynomialTwoQueryTemplate :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Sys O : Type) [Fintype Sys] [DecidableEq Sys] [Fintype O] [DecidableEq O]
        (n m : ℕ) (e : Sys ⊕ Fin n ≃ O × Fin m) (ctrl : Fin m → Bool)
        (W₀ W₁ : Matrix (Sys ⊕ Fin n) (Sys ⊕ Fin n) ℂ),
        W₀ ∈ Matrix.unitaryGroup _ ℂ → W₁ ∈ Matrix.unitaryGroup _ ℂ →
        ∀ (K w : ℝ), 1 ≤ K → 0 ≤ w →
        ∀ p : ℝ[X], p.comp (-X) = -p →
          (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |p.eval x| ≤ 1 / 2) →
          let Size := fun k t : ℕ => (Fin (k + 1) × Sys) ⊕ Fin t
          ∃ (k t m' : ℕ) (e₀ e₁ : Size k t ≃ O × Fin m') (a₀ a₁ : Fin m' → Bool)
            (G₀ G₁ G₂ : Matrix (Size k t) (Size k t) ℂ),
            G₀ ∈ Matrix.unitaryGroup _ ℂ ∧ G₁ ∈ Matrix.unitaryGroup _ ℂ ∧
            G₂ ∈ Matrix.unitaryGroup _ ℂ ∧
            ∀ (Q : Matrix O O ℂ) (Y : Matrix Sys Sys ℂ) (Γ : Matrix (Fin n) Sys ℂ),
              Q ∈ Matrix.unitaryGroup O ℂ → Yᴴ = Y →
              let S := W₁ * callOp e false ctrl Q * W₀
              IsTransducer S (cayley Y) Γ → IsUnit (1 - tBlock S) →
              resolventNorm S ≤ K → wComplexity Γ ≤ w →
              let T := G₂ * callOp e₁ true a₁ Q * G₁ * callOp e₀ false a₀ Q * G₀
              let Z := ((2 * Complex.I)⁻¹ : ℂ) • ((cayley Y)ᴴ - cayley Y)
              ∃ (V : Matrix (Fin (k + 1) × Sys) (Fin (k + 1) × Sys) ℂ)
                (Δ : Matrix (Fin t) (Fin (k + 1) × Sys) ℂ),
                IsTransducer T V Δ ∧ IsUnit (1 - tBlock T) ∧
                resolventNorm T ≤ K + C * (max 1 p.natDegree : ℕ) * (1 + w) ∧
                blockOf V 0 = aeval Z (p.map Complex.ofRealHom) := by sorry
