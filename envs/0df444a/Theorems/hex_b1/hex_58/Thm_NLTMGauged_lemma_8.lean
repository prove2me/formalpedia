-- Prove2me | Theorems.hex_b1.hex_58.Thm_NLTMGauged_lemma_8
-- name    : NLTMGauged.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:15.86394+00:00
-- url     : https://prove2.me/theorems/b1585898-ddb1-5f66-b2df-419eda955a2f
-- title:
--   Lemma 8 — rank divisibility: small leakage outside V_t ⊗ A and 2t + c_a w √max{1,s} < d(C) force dim C | dim ker Ĥ
-- statement:
--   For every $0<a<1/2$ there is a constant $c_a>0$ with the following property. Let $\mathcal C\ne\{0\}$ be a code on $n$ qubits, $A=\mathbb C^{d_A}$ a finite auxiliary system, $0\le t\le n$ an integer, $Q:=\Pi_{V_t}\otimes I_A$, and $\hat H=\sum_{j=1}^sg_j$ with nonzero kernel, where the $g_j$ are commuting orthogonal projectors on the qubits and $A$, each acting on at most $w$ of the $n$ qubits. If $\|\Pi_{\ker\hat H}(I-Q)\Pi_{\ker\hat H}\|_\infty<1-2a$ and $2t+c_aw\sqrt{\max\{1,s\}}<d(\mathcal C)$, then $\dim\mathcal C\mid\dim\ker\hat H$.
--
--   Differences from the source:
--   - encoding: A a finite auxiliary system → A = ℂ^{dA} for some dA ∈ ℕ; reason: every finite-dimensional system is ℂ^{dA}
--   - encoding: g_j acts on at most w of the n qubits → ∃ R with |R| ≤ w and g_j = g'_j ⊗ I on the qubits outside R (g'_j on R and A); reason: the paper's meaning
--   - encoding: d(C) ∈ ℕ (smallest support of a detected operator) → codeDistance C ∈ ℕ∞, ⊤ when no operator is detected; comparisons with reals via ENNReal.ofReal; reason: no instance changes; for dim C = 1 the paper's minimum is over an empty set
--   - reading: 'for every 0 < a < 1/2 there is a constant c_a > 0', printed after C, A, t and Ĥ are fixed → ∃ c_a quantified before n, C, d_A, t, s, w and the g_j (depending on a only); reason: the subscript names a as its only parameter and the proof sets c_a := 1 + ½ ln(2/a) (PDF 16), independent of everything else
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Lemma 8, p. 7

import Mathlib
import Definitions.hex_d2.hex_0a.Def_NLTMGauged_Code

open Matrix

namespace NLTMGauged

/-- **Lemma 8** (rank divisibility, arXiv:2609.40220v1, p. 7). Let `C ≠ {0}` be a code on `n`
qubits, `A = ℂ^{dA}` a finite auxiliary system, `0 ≤ t ≤ n`, `Q := Π_{V_t} ⊗ I_A`, and
`Ĥ = Σ_{j=1}^s g_j` with nonzero kernel, the `g_j` commuting orthogonal projectors on the qubits and
`A`, each acting on at most `w` of the `n` qubits. For every `0 < a < 1/2` there is a constant
`c_a > 0` (depending on `a` only) such that `‖Π_{ker Ĥ}(I − Q)Π_{ker Ĥ}‖_∞ < 1 − 2a` and
`2t + c_a w √(max{1, s}) < d(C)` imply `dim C ∣ dim ker Ĥ`. -/
theorem lemma_8 (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) :
    ∃ ca : ℝ, 0 < ca ∧
      ∀ (n : ℕ) (C : Submodule ℂ ((Fin n → Fin 2) → ℂ)) (dA t s w : ℕ)
        (g : Fin s → Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ),
        C ≠ ⊥ → t ≤ n → (∀ j, IsOrthProj (g j)) → (∀ j j', g j * g j' = g j' * g j) →
        (∀ j, ∃ R : Finset (Fin n), R.card ≤ w ∧ SupportedWithAux (g j) R) →
        matKer (∑ j, g j) ≠ ⊥ →
        opNorm (projOnto (matKer (∑ j, g j)) *
            (1 - Matrix.kronecker (projOnto (errorSpace C t)) (1 : Matrix (Fin dA) (Fin dA) ℂ)) *
            projOnto (matKer (∑ j, g j))) < 1 - 2 * a →
        ENNReal.ofReal (2 * t + ca * w * Real.sqrt (max 1 s)) < ((codeDistance C : ℕ∞) : ENNReal) →
        Module.finrank ℂ C ∣ Module.finrank ℂ (matKer (∑ j, g j)) := by sorry

end NLTMGauged
