-- Prove2me | Theorems.hex_da.hex_0a.Thm_OAI_NumberTheory_Transcendence_schanuel
-- name    : OAI.NumberTheory.Transcendence.schanuel
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T17:09:47.961064+00:00
-- url     : https://prove2.me/theorems/da0a69eb-464f-58e6-9b30-2a3be1fa14fb
-- title:
--   Theorem 1.1 — Schanuel's conjecture (rationally independent case)
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1** (Schanuel's conjecture). *For any $z = (z_1, \dots, z_m) \in \mathbb{C}^m$,*
--   $$\mathrm{trdeg}_{\mathbb{Q}}\, \mathbb{Q}(z_1, \dots, z_m, e^{z_1}, \dots, e^{z_m}) \;\ge\; \mathrm{rk}_{\mathbb{Q}}\, z.$$
--   ” The same page continues: “For rationally independent $z_j$ the lower bound is $m$. Conversely, applying this case to a basis chosen from the $z_j$ gives the stated inequality.”
--
--   The statement is that rationally independent case: for every $n$ and every $\mathbb{Q}$-linearly independent family `z : Fin n → ℂ`, the transcendence degree over $\mathbb{Q}$ of the subfield of $\mathbb{C}$ generated over $\mathbb{Q}$ by the $z_i$ and the $e^{z_i}$ (`adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))`, with `Algebra.trdeg`, a cardinal) is at least $n$. This is OpenAI's comparator statement `OAI.NumberTheory.Transcendence.schanuel`, unchanged.
--
--   *Formalization note.* The paper's Theorem 1.1 is stated for arbitrary tuples with the bound $\mathrm{rk}_{\mathbb{Q}}\, z$; the Lean states the case in which the entries are rationally independent, which is the form the abstract gives (p. 1): “If $m$ complex numbers are linearly independent over the rationals, then among these numbers and their exponentials at least $m$ are algebraically independent over $\mathbb{Q}$.” The paper's remark quoted above derives the general inequality from this case, by choosing a basis among the entries. The abstract's wording speaks of $m$ algebraically independent numbers among the $2m$ numbers; the Lean states the lower bound on the transcendence degree of the field they generate. The quantity $\mathrm{rk}_{\mathbb{Q}}\, z$ does not appear in the Lean, and the reduction of the general inequality to the independent case, which the paper gives in the sentence quoted above, is not part of the statement.
-- source:
--   OpenAI, Schanuel's conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/Schanuel.lean (result family 382), Apache License 2.0

import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic

open scoped Real Complex
open IntermediateField

namespace OAI.NumberTheory.Transcendence

theorem schanuel (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z) :
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) := by
  sorry

end OAI.NumberTheory.Transcendence
