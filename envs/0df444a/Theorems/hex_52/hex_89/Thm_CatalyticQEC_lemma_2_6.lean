-- Prove2me | Theorems.hex_52.hex_89.Thm_CatalyticQEC_lemma_2_6
-- name    : CatalyticQEC.lemma_2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:27.700945+00:00
-- url     : https://prove2.me/theorems/5289db78-4e48-5baa-966e-90da47a9f03c
-- title:
--   Lemma 2.6 — performing U then measuring A equals measuring U^{−1}AU then performing U
-- statement:
--   Let $U$ be a unitary and $A$ an observable (Hermitian) on a finite-dimensional space. Then $U^{-1}AU$ has the same eigenvalues as $A$; if $\Pi_\lambda$ is the orthogonal projector onto the $\lambda$-eigenspace of $A$, then $U^{-1}\Pi_\lambda U$ is the orthogonal projector onto the $\lambda$-eigenspace of $U^{-1}AU$; and the instruments agree element by element: $\Pi_\lambda U=U(U^{-1}\Pi_\lambda U)$.
--
--   Differences from the source:
--   - reading: "performing U followed by measuring A" / "measuring U^{−1}AU followed by performing U" → the instruments {Π_λ U} and {U (U^{−1} Π_λ U)} indexed by λ, Π_λ the orthogonal projector onto ker(A − λ); reason: the proof's own formalization (p. 17)
--   - encoding: U^{−1} → star U; reason: U is unitary
-- source:
--   arXiv:quant-ph/0608027v2, Lemma 2.6, p. 17

import Mathlib
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Lemma 2.6 (p. 17).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Lemma 2.6** (p. 17). For a unitary `U` and an observable `A`: `U^{-1} A U` has the same eigenvalues
as `A`; if `Π_λ` is the projector onto the `λ`-eigenspace of `A` then `U^{-1} Π_λ U` is the projector onto
the `λ`-eigenspace of `U^{-1} A U`; and the instrument "perform `U`, then measure `A`", `{Π_λ U}`, equals
"measure `U^{-1} A U`, then perform `U`", `{U (U^{-1} Π_λ U)}`, element by element. -/
theorem lemma_2_6 {ι : Type} [Fintype ι] [DecidableEq ι] (U A : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hA : A.IsHermitian) :
    (∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) lam ↔
      Module.End.HasEigenvalue (Matrix.toLin' (star U * A * U)) lam) ∧
    (∀ (lam : ℂ) (P : Matrix ι ι ℂ), IsEigenProjector A lam P →
      IsEigenProjector (star U * A * U) lam (star U * P * U) ∧ P * U = U * (star U * P * U)) := by sorry

end CatalyticQEC
