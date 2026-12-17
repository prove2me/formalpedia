-- Prove2me | Theorems.hex_d2.hex_d7.Thm_ShadowIncapacity_lemma_S11
-- name    : ShadowIncapacity.lemma_S11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:24.697642+00:00
-- url     : https://prove2.me/theorems/d2d73172-6887-55ce-8b69-3102fc1ef944
-- title:
--   Lemma S11 — J is an adjoint-preserving exact reconstruction, (Λᶜ)† ∘ J = Λ, and J is not positive
-- statement:
--   The map $J$ of Eq. (S73) is complex-linear and adjoint preserving, $J(Y^\dagger)=J(Y)^\dagger$, and $(\Lambda^c)^\dagger\circ J=\Lambda^\dagger=\Lambda$ (S74); equivalently $J^\dagger\circ\Lambda^c=\Lambda$ (S75). The map $J$ is not positive: some positive semidefinite $Y$ has $J(Y)\not\succeq0$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2607.24693v3, Lemma S11, p. S15, PDF 24

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Lemma S11** (Exact observable reconstruction; arXiv:2607.24693v3, p. S15). The map `J` of
Eq. (S73) is complex-linear and adjoint preserving, `J(Y†) = J(Y)†`, and satisfies
`(Λ^c)† ∘ J = Λ† = Λ` (S74); equivalently `J† ∘ Λ^c = Λ` (S75). The map `J` is not positive. -/
theorem lemma_S11 :
    IsCLinear Jsh ∧ IsAdjPres Jsh ∧
    (∀ Y : Op (Fin 3), hsAdj Λc (Jsh Y) = Λ Y) ∧ (∀ Y : Op (Fin 3), hsAdj Λ Y = Λ Y) ∧
    (∀ X : Op (Fin 3), hsAdj Jsh (Λc X) = Λ X) ∧
    ¬ (∀ Y : Op (Fin 3), Y.PosSemidef → (Jsh Y).PosSemidef) := by sorry

end ShadowIncapacity
