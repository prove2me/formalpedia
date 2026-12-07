-- Prove2me | Theorems.hex_ba.hex_f9.Thm_QIPCPQMA_lemma_9_6
-- name    : QIPCPQMA.lemma_9_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:21.542641+00:00
-- url     : https://prove2.me/theorems/baf9aad9-a496-5d68-9c15-9915883fde4c
-- title:
--   Lemma 9.6 — $Z_{\mathsf I}$ and $Q_r$ agree on consistent reports
-- statement:
--   There is a universal constant $K_0>0$ such that, in the setting of Section 3 with $r=M/m$ blocks, for every state $|\varphi\rangle=\sum\alpha_{o,i,x,a}|o\rangle_{\mathsf O}|i\rangle_{\mathsf I}|x\rangle_{\mathsf X}|a\rangle_{\mathsf A}$ ($\mathsf O=(\mathsf P,\mathsf W)$) after the measurement procedure and every $h$ with $h(x)=f(KE_WD_W(x))$,
--
--   $$\big\|Z_{\mathsf I}|\varphi\rangle-Q_r|\varphi\rangle\big\|^2\ \le\ K_0\sum|\alpha_{o,i,x,a}|^2\cdot 1\big(h(x)\neq i\big).$$
--
--   Measuring the reported bit $\mathsf I$ is thus as good as evaluating the logical observable on the reported record, up to the weight of inconsistent reports.
--
--   Differences from the source:
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - encoding: Θ(1) (resp. Θ(·)) upper bound → ∃ K₀ > 0 chosen before all data (code, block size, state, prover, f); reason: the constant is universal; quantifying it first prevents an instance-dependent constant
--   - encoding: Q_r = Q_{r,W} of (3) and Z_I on the system O I X A → Q_r is the phase (−1)^{f(K E_W D_W(x_1, …, x_r))} (T in |0⟩) and Z_I the phase (−1)^i; reason: with T in |0⟩, Q_r reads only the reported blocks X_1, …, X_r, so the basis of the W register is immaterial
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 40, PDF 43, Lemma 9.6

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace QIPCPQMA

open Classical

open Matrix

/-- arXiv:2606.09588v1, Lemma 9.6 (p. 40, PDF 43). There is a universal constant `K₀ > 0` (the
`Θ(1)`) such that, in the setting of Section 3 with `r = M/m` blocks, for every state
`|φ⟩ = ∑ α_{o,i,x,a} |o⟩_O|i⟩_I|x⟩_X|a⟩_A` (`O = (P, W)`) after the measurement procedure and
every `h` with `h(x) = f(K E_W D_W(x))`,
`‖Z_I φ − Q_r φ‖² ≤ K₀ ∑ |α_{o,i,x,a}|² 1(h(x) ≠ i)`; here `Q_r` (with `T` in `|0⟩`) is the
phase `(-1)^{f(K E_W D_W(x_1, …, x_r))}` and `Z_I` the phase `(-1)^i`. -/
theorem lemma_9_6 :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m → ∀ {la : ℕ} (f : F2Vec C.B → ZMod 2)
      (h : F2Vec C.M → ZMod 2), (∀ x, h x = f (C.K W *ᵥ (C.E W *ᵥ C.D W x))) →
      ∀ α : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la → ℂ, nsq α = 1 →
      nsq (phaseOp (fun q : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la => q.2.1) *ᵥ α -
          phaseOp (fun q : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la =>
            f (C.K W *ᵥ (C.E W *ᵥ C.D W (partialMix m r q.2.2.1 q.1.2)))) *ᵥ α) ≤
        K₀ * ∑ q, ‖α q‖ ^ 2 * (if h q.2.2.1 ≠ q.2.1 then 1 else 0) := by sorry

end QIPCPQMA
