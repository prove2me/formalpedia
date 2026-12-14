-- Prove2me | Theorems.hex_ca.hex_87.Thm_OAI_NumberTheory_Transcendence_PadicSchanuel_trdeg_ge_rationalRank
-- name    : OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T12:27:44.999101+00:00
-- url     : https://prove2.me/theorems/ca8701ab-549f-556a-b644-a502afca09ee
-- title:
--   Theorem A — the full $p$-adic Schanuel conjecture
-- statement:
--   OpenAI, p. 1: “**Theorem A** (Full $p$-adic Schanuel conjecture). *For every $z \in D_p^n$, $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(z, Ez) \ge r(z)$.*”
--
--   The statement: for every prime $p$, every $n$ and every $n$-tuple $z$ of elements of $\mathbb{C}_p$ (`ℂ_[p]`, the completion of an algebraic closure of $\mathbb{Q}_p$) with $\|z_i\| < p^{-1/(p-1)}$ for all $i$ (`expRadius p`), the rational rank of $z$ (`rationalRank z`, the dimension over $\mathbb{Q}$ of the $\mathbb{Q}$-span of the $z_i$) is at most the transcendence degree over $\mathbb{Q}$, as a cardinal, of the subfield of $\mathbb{C}_p$ generated over $\mathbb{Q}$ by the $z_i$ and the $\exp(z_i)$.
--
--   *Formalization note.* The paper writes the disk as $D_p = \{z : v_p(z) > 1/(p-1)\}$ with $v_p(p) = 1$; the Lean writes it as the norm condition $\|z_i\| < p^{-1/(p-1)}$ for the norm of $\mathbb{C}_p$ with $\|p\| = p^{-1}$, which is the same set. The paper's $E = \exp_p$ is the sum of the exponential series on $D_p$; the Lean uses Mathlib's `NormedSpace.exp`, the sum of the same series in the topology of $\mathbb{C}_p$, which agrees with it on $D_p$, the only points where the statement applies it. The paper's $\mathbb{Q}(z, Ez)$ is written as `IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))`, and $r(z)$ as `rationalRank z` with the natural number cast to a cardinal. The paper's prime $p$ (“Let $p$ be any prime”) is the hypothesis `[Fact p.Prime]`.
-- source:
--   OpenAI, The p-adic Schanuel conjecture, OpenAI Math Release preprint, December 9, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf, p. 1, Theorem A (first assertion); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicSchanuel.lean (result family 382), Apache License 2.0

import Definitions.hex_bf.hex_00.Def_PadicSchanuel
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Normed.Field.Instances

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PadicComplex NormedSpace KaehlerDifferential

theorem trdeg_ge_rationalRank (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])
    (hz : ∀ i, ‖z i‖ < expRadius p) :
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))) := by
  sorry

end OAI.NumberTheory.Transcendence.PadicSchanuel
