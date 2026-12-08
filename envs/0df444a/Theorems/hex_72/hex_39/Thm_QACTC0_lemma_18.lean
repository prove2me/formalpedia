-- Prove2me | Theorems.hex_72.hex_39.Thm_QACTC0_lemma_18
-- name    : QACTC0.lemma_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:18.177235+00:00
-- url     : https://prove2.me/theorems/72396f2e-2fe3-5812-a17e-80bf5a0bb3be
-- title:
--   Lemma 18 — the W test: $C|x,0^{n+a},b\rangle=|x\rangle|\psi_{x,b}\rangle$
-- statement:
--   **Lemma 18.** There are a depth $D$ and a constant $K$ such that for every $n\ge1$ there are $a\le K(n+1)^K$, a depth-$D$ QAC circuit $C$ on the registers $x$ ($n$ qubits), work ($n+a$ qubits) and $b$ (one qubit), and unit vectors $|\phi_x\rangle$ on the work register with $\langle0^{n+a}|\phi_x\rangle=0$, such that for every $x\in\{0,1\}^n$ and $b\in\{0,1\}$
--   $$C|x,0^{n+a},b\rangle=|x\rangle\Big(\frac{n-2|x|}{n}|0^{n+a}\rangle|b\rangle+\sqrt{1-\Big(\frac{n-2|x|}{n}\Big)^2}\,|\phi_x\rangle|b\oplus1\rangle\Big).$$
--
--   Differences from the source:
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size, $a=\mathrm{poly}(n)$ → $a\le K(n+1)^K$ at fixed depth $D$; reason: gates at most $(2D+1)\cdot$qubits
--   - encoding: $|\phi_x\rangle$ orthogonal to $|0^{n+a}\rangle$ → the coefficient of $|0^{n+a}\rangle$ in $\phi_x$ is $0$; reason: same condition for a vector in the computational basis
--   - encoding: $n$ unrestricted → $n\ge1$; reason: the statement divides by $n$
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Lemma 18, p. 15

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_4b.hex_e3.Def_GeoQAC_Supplement_hammingWeight

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Lemma 18** (the W test; arXiv:2601.03243v1, p. 15). There is a constant-depth polynomial-size QAC
circuit `C` such that for every `x ∈ {0,1}^n` and `b ∈ {0,1}`,
`C|x, 0^{n+a}, b⟩ = |x⟩( ((n − 2|x|)/n) |0^{n+a}⟩|b⟩ + √(1 − ((n − 2|x|)/n)²) |φ_x⟩|b ⊕ 1⟩ )`,
`a = poly(n)`, with `|φ_x⟩` a unit vector orthogonal to `|0^{n+a}⟩` depending on `x` only.
Registers: `x` (`inl`), the `n + a` work qubits (`inr ∘ inl`), the bit `b` (`inr (inr ())`). -/
theorem lemma_18 :
    ∃ D K : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ (a : ℕ) (C : QACCircuit (Fin n ⊕ (Fin (n + a) ⊕ Unit)) D)
        (φ : (Fin n → Bool) → (Fin (n + a) → Bool) → ℂ),
        a ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          IsUnitVec (φ x) ∧ φ x (fun _ => false) = 0 ∧
          ∀ b : Bool,
            C.matrix *ᵥ basisVec (Sum.elim x (Sum.elim (fun _ => false) (fun _ => b))) =
              fun y => (if ∀ i, y (Sum.inl i) = x i then 1 else 0) *
                (((((n : ℝ) - 2 * hammingWeight x) / n : ℝ) : ℂ) *
                    (if (∀ j, y (Sum.inr (Sum.inl j)) = false) ∧ y (Sum.inr (Sum.inr ())) = b
                      then 1 else 0) +
                  ((Real.sqrt (1 - (((n : ℝ) - 2 * hammingWeight x) / n) ^ 2) : ℝ) : ℂ) *
                    φ x (fun j => y (Sum.inr (Sum.inl j))) *
                    (if y (Sum.inr (Sum.inr ())) = !b then 1 else 0)) := by sorry

end QACTC0
