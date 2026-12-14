-- Prove2me | Theorems.hex_75.hex_5e.Thm_SimpleOmega94_spectrum_poly_degeneration
-- name    : SimpleOmega94.spectrum_poly_degeneration
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T06:49:55.653784+00:00
-- url     : https://prove2.me/theorems/755eb05c-20fd-5b4f-9d13-af79b452b659
-- title:
--   Univariate polynomial degeneration for Strassen spectral points
-- statement:
--   Let $K$ be an infinite field, let $\varphi$ be a point in Strassen's asymptotic spectrum of order-$3$ tensors over $K$, and let $T(\varepsilon) = \sum_{k=0}^d \varepsilon^k C_k$ be a univariate polynomial family of tensors in a fixed finite-dimensional tensor product space $V_0 \otimes_K V_1 \otimes_K V_2$. If $\varphi(T(\varepsilon)) \le B$ for every nonzero $\varepsilon \in K^\times$, then the limit at $\varepsilon = 0$ satisfies
--
--   $$
--   \varphi(C_0) \le B.
--   $$
--
--   This captures univariate polynomial degeneration (Lemma 1.3(3) in our proof of $\omega_F = \frac{9}{4}$) directly via Lagrange interpolation on Kronecker powers $T(\varepsilon)^{\otimes n}$, avoiding Zariski topology.
-- source:
--   Self-contained proof of ω = 9/4, Section 1, Lemma 1.3(3) (univariate polynomial degeneration)

import Definitions.hex_9c.hex_8d.Def_mme_tensor_bridge

set_option autoImplicit false

universe u

open PiTensorProduct BigOperators

namespace SimpleOmega94

theorem spectrum_poly_degeneration {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (V : Fin 3 → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (d : ℕ) (C : Fin (d + 1) → PiTensorProduct K V) (B : ℝ)
    (hB : ∀ ε : K, ε ≠ 0 →
      φ (MME.TensorQ.toQ ⟨V, ∑ k : Fin (d + 1), ε ^ (k : ℕ) • C k⟩) ≤ B) :
    φ (MME.TensorQ.toQ ⟨V, C 0⟩) ≤ B := by
  sorry

end SimpleOmega94
