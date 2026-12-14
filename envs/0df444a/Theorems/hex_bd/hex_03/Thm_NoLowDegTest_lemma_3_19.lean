-- Prove2me | Theorems.hex_bd.hex_03.Thm_NoLowDegTest_lemma_3_19
-- name    : NoLowDegTest.lemma_3_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:26.513046+00:00
-- url     : https://prove2.me/theorems/bd0398b7-e671-561a-b1d2-6417fe834d0f
-- title:
--   Lemma 3.19 — $\rho_0=q^{-mt}\sum_{X,Y}\mathbf 1\{XX^\top=YY^\top,X1_t=Y1_t\}|X\rangle\langle Y|$
-- statement:
--   Let $q$ be prime and $m,t\in\mathbb N$. The state $\rho_0$ (the average of $|\psi_{f_{Q,\ell}}\rangle\langle\psi_{f_{Q,\ell}}|^{\otimes t}$ over uniform $Q\in\mathbb F_q^{m\times m}$, $\ell\in\mathbb F_q^m$) satisfies
--   $$\rho_0=q^{-mt}\sum_{X,Y\in\mathbb F_q^{m\times t}}\mathbf 1\{XX^\top=YY^\top\text{ and }X1_t=Y1_t\}|X\rangle\langle Y|.$$
--
--   Differences from the source: none.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 3.19, p. 18

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 3.19, arXiv:2608.00265v1, p. 18: `ρ0 = q^{−mt} ∑_{X,Y ∈ F_q^{m×t}} 1{XXᵀ = YYᵀ and
X1_t = Y1_t} |X⟩⟨Y|`. -/
theorem lemma_3_19 (m q t : ℕ) [Fact q.Prime] (X Y : Fin t → (Fin m → ZMod q)) :
    rho0 m q t X Y =
      ((q : ℂ) ^ (m * t))⁻¹ *
        (if colMat X * (colMat X)ᵀ = colMat Y * (colMat Y)ᵀ ∧
            colMat X *ᵥ (fun _ => (1 : ZMod q)) = colMat Y *ᵥ (fun _ => (1 : ZMod q))
          then 1 else 0) := by sorry

end NoLowDegTest
