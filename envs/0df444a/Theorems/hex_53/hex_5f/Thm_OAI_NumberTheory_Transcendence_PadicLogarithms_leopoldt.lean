-- Prove2me | Theorems.hex_53.hex_5f.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_leopoldt
-- name    : OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T17:38:25.078266+00:00
-- url     : https://prove2.me/theorems/535f88ae-05e1-5c33-9654-d5cb6b6f8973
-- title:
--   Theorem 1.2(i) — Leopoldt's conjecture
-- statement:
--   OpenAI, p. 3: “**Theorem 1.2.** *Let $F$ be a number field of signature $(r_1, r_2)$ and $p$ a prime.* **(i) Leopoldt's conjecture.** *The map* $\mathcal{O}_F^\times \otimes_{\mathbf{Z}} \mathbf{Q}_p \longrightarrow \prod_{v \mid p} F_v$, $u \longmapsto (\log_p u)_{v \mid p}$ *is injective and hence has rank $r_1 + r_2 - 1$.*” The paper adds: “Extending scalars to $\mathbf{C}_p$ in (i) gives the matrix of $p$-adic logarithms above.”
--
--   The statement: let $F$ be a number field, $p$ a prime, `ε` a family of units of the ring of integers `𝓞 F`, indexed by a finite type `ι`, and `B` a basis over $\mathbb{Z}$ of the additive group of the unit group modulo its torsion subgroup (`NumberField.Units.torsion F`), such that the class of each `ε i` is the basis vector `B i`. Then the matrix with one row for each field embedding $\sigma : F \to \mathbb{C}_p$ over $\mathbb{Q}$ and one column for each `i`, with entry `log (σ (ε i))`, has rank over `ℂ_[p]` equal to `NumberField.Units.rank F`, which Mathlib defines as the number of infinite places of $F$ minus one, that is $r_1 + r_2 - 1$.
--
--   *Formalization note.* The Lean states the rank of the matrix of $p$-adic logarithms of a system of fundamental units, the form in which the paper poses the question on p. 2 (“Does the matrix $\big(\log_p \sigma(\varepsilon_j)\big)_{\sigma, j}$, with rows now indexed by the embeddings into $\mathbf{C}_p$, still have rank $r$?”), and not the injectivity of the map $\mathcal{O}_F^\times \otimes_{\mathbf{Z}} \mathbf{Q}_p \to \prod_{v \mid p} F_v$ itself. A system of fundamental units is any family `ε` of units whose classes modulo torsion form a $\mathbb{Z}$-basis `B`; the rank is compared with `NumberField.Units.rank F`. The note on `log` is as in the bundle's note.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross–Kuz’min, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf, p. 3, Theorem 1.2(i); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicLogarithms.lean (result family 382), Apache License 2.0

import Definitions.hex_d8.hex_57.Def_PadicLogarithms
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial

attribute [local instance 2000] Valued.completable

open NumberField

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

theorem leopoldt :
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))),
    (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = Units.rank F := by
  sorry

end OAI.NumberTheory.Transcendence.PadicLogarithms
