-- Prove2me | Theorems.hex_6d.hex_bc.Thm_QRandSelfRed_lemma_3_6
-- name    : QRandSelfRed.lemma_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:16.179473+00:00
-- url     : https://prove2.me/theorems/6dbc88f6-a3de-5964-9817-825acf858fcb
-- title:
--   Lemma 3.6 — fixed-point amplitude amplification with Õ(λ^{−1/2} log(1/η)) uses of A, A†: zero stays zero, p ≥ λ gives ≥ 1 − η, flagged part ∝ Π_flag A|0⟩
-- statement:
--   There is a universal constant $C$ such that for every $0<\lambda\le1$ and $0<\eta<1$ there is a recipe (a word in $A$, $A^\dagger$, source phases $e^{i\theta|0\rangle\langle0|}$, flag phases $e^{i\theta\Pi_{\rm flag}}$ and global phases, depending only on $\lambda,\eta$) with at most $C\lambda^{-1/2}\log_2(2/\eta)(\log_2(2+1/\lambda+1/\eta))^C$ uses of $A$ and $A^\dagger$, such that for every finite-dimensional space $\mathbb C^\iota$, source basis vector $|0\rangle=|i_0\rangle$, unitary $A$ and orthogonal projector $\Pi_{\rm flag}$, with $p=\|\Pi_{\rm flag}A|0\rangle\|^2$ and final state $\psi=\mathrm{Amp}_{\lambda,\eta}(A,\Pi_{\rm flag})|0\rangle$: (1) if $p=0$ then $\Pi_{\rm flag}\psi=0$; (2) if $p\ge\lambda$ then $\|\Pi_{\rm flag}\psi\|^2\ge1-\eta$; (3) if $p>0$ then $\Pi_{\rm flag}\psi=c\,\Pi_{\rm flag}A|0\rangle$ for some $c\in\mathbb C$.
--
--   Differences from the source:
--   - reading: a lower bound λ > 0 → 0 < λ ≤ 1; reason: λ lower-bounds the probability p ≤ 1; for λ > 1 clause 2 is empty while λ^{−1/2} → 0 would forbid even one use of A
--   - reading: "uses of A, A† and the standard QSVT primitives" → a recipe over A, A†, source phase, flag phase and global phase chosen from (λ, η) only; the count bounds the uses of A and A†; reason: projector-controlled rotations e^{iφ(2Π−I)} are a flag or source phase times a global phase; the construction is independent of A and Π_flag as in [GSL+19]
--   - encoding: a unitary A, a one-dimensional source space spanned by |0⟩, a target projector Π_flag → A in the unitary group of ℂ^ι (ι finite), |0⟩ a basis vector |i₀⟩, Π_flag Hermitian and idempotent; reason: a choice of basis of a finite-dimensional space
--   - reading: the factor log(1/η) with η ∈ (0,1) → log₂(2/η) = 1 + log₂(1/η); reason: log(1/η) → 0 as η → 1 while any procedure makes at least one query; the additive 1 is the usual convention and changes nothing for η ≤ 1/2
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 3.6, p. 16

import Definitions.hex_c1.hex_3e.Def_QRandSelfRed_Amp

namespace QRandSelfRed

open Matrix

/-- **Lemma 3.6 (Fixed-point amplitude amplification)** (arXiv:2609.39823v1, Lemma 3.6, p. 16).
"Let `A` be a unitary, let `Π_src` be the projection onto a one-dimensional source space spanned
by `|0⟩`, and let `Π_flag` be a target projector. Put `p := ‖Π_flag A|0⟩‖²`. Given a lower bound
`λ > 0` and an error parameter `η ∈ (0, 1)`, there is a unitary `Amp_{λ,η}(A, Π_flag)` using
`Õ(λ^{−1/2} log(1/η))` uses of `A`, `A†`, and the standard QSVT primitives, with the following
guarantees: 1. If `p = 0`, then the final state has zero support on `Π_flag`. 2. If `p ≥ λ`,
then the final state has support on `Π_flag` with probability at least `1 − η`. 3. More
precisely, when `p > 0`, the projection of the final state onto the flagged subspace is a scalar
multiple of `Π_flag A|0⟩`."

With one universal `C`: for every `0 < λ ≤ 1` and `0 < η < 1` there is a recipe (a word in `A`,
`A†`, source phases, flag phases and global phases, chosen from `λ, η` only) with at most
`C λ^{−1/2} log₂(2/η) (log₂(2 + 1/λ + 1/η))^C` uses of `A` and `A†`, such that for every finite
space, every source basis vector `|0⟩ = |i₀⟩`, every unitary `A` and every orthogonal projector
`P = Π_flag`, the final state `ψ = Amp|i₀⟩` satisfies the three guarantees. -/
theorem lemma_3_6 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lam η : ℝ), 0 < lam → lam ≤ 1 → 0 < η → η < 1 →
        ∃ steps : List AmpStep,
          (ampUses steps : ℝ) ≤
            C * lam ^ (-(1 : ℝ) / 2) * logInv η * polylog C (1 / lam + 1 / η) ∧
          ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (A P : Matrix ι ι ℂ),
            A ∈ Matrix.unitaryGroup ι ℂ → Pᴴ = P → P * P = P →
            (∑ i, ‖(P *ᵥ (A *ᵥ Pi.single i₀ 1)) i‖ ^ 2 = 0 →
                P *ᵥ (ampMat i₀ A P steps *ᵥ Pi.single i₀ 1) = 0) ∧
            (lam ≤ ∑ i, ‖(P *ᵥ (A *ᵥ Pi.single i₀ 1)) i‖ ^ 2 →
                ∑ i, ‖(P *ᵥ (ampMat i₀ A P steps *ᵥ Pi.single i₀ 1)) i‖ ^ 2 ≥ 1 - η) ∧
            (0 < ∑ i, ‖(P *ᵥ (A *ᵥ Pi.single i₀ 1)) i‖ ^ 2 →
                ∃ c : ℂ, P *ᵥ (ampMat i₀ A P steps *ᵥ Pi.single i₀ 1) =
                  c • (P *ᵥ (A *ᵥ Pi.single i₀ 1)))
          := by sorry
