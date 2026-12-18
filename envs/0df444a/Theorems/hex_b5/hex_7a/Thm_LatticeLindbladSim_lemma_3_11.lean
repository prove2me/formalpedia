-- Prove2me | Theorems.hex_b5.hex_7a.Thm_LatticeLindbladSim_lemma_3_11
-- name    : LatticeLindbladSim.lemma_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:21.354667+00:00
-- url     : https://prove2.me/theorems/b57a5b75-bbae-5d26-9d1b-924f9aefc118
-- title:
--   Lemma 3.11 — explicit cos/sinc block form of e^{−i√δ(L⊗σ† + h.c.)}
-- statement:
--   On $H_S\otimes\mathbb C^2$ with $H_S$ finite-dimensional, let $V=L\otimes\sigma^\dagger+L^\dagger\otimes\sigma$, $\sigma=|0\rangle\langle1|$. For every operator $L$ and $\delta\ge0$, $e^{-i\sqrt\delta V}=\sum_{a,b\in\{0,1\}}(\sqrt\delta)^{a\oplus b}R^{(\delta)}_{a,b}(L)\otimes|a\rangle\langle b|$ with $R_{0,0}=\cos(\sqrt\delta\sqrt{L^\dagger L})$, $R_{1,0}=-iL\,\mathrm{sinc}(\sqrt\delta\sqrt{L^\dagger L})$, $R_{1,1}=\cos(\sqrt\delta\sqrt{LL^\dagger})$, $R_{0,1}=-iL^\dagger\mathrm{sinc}(\sqrt\delta\sqrt{LL^\dagger})$ (continuous functional calculus, $\mathrm{sinc}\,0=1$).
--
--   Differences from the source:
--   - reading: the Hilbert space H_S → H_S = ℂ^ι for an arbitrary finite type ι; reason: H_S is the system of n qudits throughout the paper
--   - encoding: δ (time step) → δ ≥ 0; reason: √δ is real only for δ ≥ 0
-- source:
--   arXiv:2609.36203v1, Lemma 3.11, p. 16

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision

set_option autoImplicit false

open Matrix
open scoped Matrix Kronecker

namespace LatticeLindbladSim

/-- **Lemma 3.11** (arXiv:2609.36203v1, p. 16). On `H_S ⊗ ℂ²` (`H_S` finite-dimensional) let
`V = L ⊗ σ† + L† ⊗ σ` with `σ = |0⟩⟨1|`. For every operator `L` and every `δ ≥ 0`,
`e^{−i√δ V} = ∑_{a,b ∈ {0,1}} (√δ)^{a ⊕ b} R^(δ)_{a,b}(L) ⊗ |a⟩⟨b|` with
`R_{0,0} = cos(√δ √(L†L))`, `R_{1,0} = −i L sinc(√δ √(L†L))`, `R_{1,1} = cos(√δ √(LL†))`,
`R_{0,1} = −i L† sinc(√δ √(LL†))`. -/
theorem lemma_3_11 {ι : Type} [Fintype ι] [DecidableEq ι] (L : Op ι) (δ : ℝ) (hδ : 0 ≤ δ) :
    NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) •
        (L ⊗ₖ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ + Lᴴ ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        ((Real.sqrt δ : ℂ) ^ (if a = b then 0 else 1)) • (Rblk δ L a b ⊗ₖ Matrix.single a b (1 : ℂ)) := by sorry

end LatticeLindbladSim
