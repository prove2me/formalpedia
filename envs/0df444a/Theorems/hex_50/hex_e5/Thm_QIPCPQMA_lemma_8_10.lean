-- Prove2me | Theorems.hex_50.hex_e5.Thm_QIPCPQMA_lemma_8_10
-- name    : QIPCPQMA.lemma_8_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:19.869271+00:00
-- url     : https://prove2.me/theorems/50e50468-4b0b-5fb4-a81c-ab4dd2d51d81
-- title:
--   Lemma 8.10 — global extraction nearly intertwines $Q_0$ and $Q_r$ (corrected: $\kappa\to\kappa_{\mathrm{eff}}$)
-- statement:
--   There is a universal constant $K_0>0$ such that, in the setting of Section 3 with $r=M/m$ blocks and $\eta_qd_{q,W}>m$, the following holds. Let $|\varphi\rangle=\sum\alpha_{p,x,w}|p\rangle_{\mathsf P}|x\rangle_{\mathsf X}(S|w\rangle_{\mathsf W})$ be the state before the global measurement extraction, $U_1,\dots,U_r$ the joint round unitaries, $U_b=U_r\cdots U_1$, and suppose that for each $j\in\{0,\dots,r\}$ the validity check of Definition 8.7 at step $j$ (with $I=(jm,M]$, on the state after $j$ rounds) rejects with probability at most $\varepsilon_j$. Then
--
--   $$\big\|U_bQ_0(|0\rangle_{\mathsf T}|\varphi\rangle)-Q_rU_b(|0\rangle_{\mathsf T}|\varphi\rangle)\big\|^2\ \le\ K_0\,\frac{r^2\cdot\mathbb E_j\,\varepsilon_j\cdot M}{\kappa_{\mathrm{eff}}\,(\eta_qd_{q,W}-m)},\qquad \kappa_{\mathrm{eff}}=\min\Big\{\kappa,\ \frac{(1-\varepsilon)M}{\eta_qd_{q,W}-m}\Big\},$$
--
--   where $\mathbb E_j$ averages over $j\in\{0,\dots,r\}$.
--
--   If the validity checks rarely reject, measuring the logical observable before the extraction ($Q_0$) or reading it off the reported record afterwards ($Q_r$) give nearly the same result.
--
--   **Remark.** The proof of Theorem 10.3 (PDF 46, eq. (11)) chooses $\kappa=\Theta(r^2M/(\eta_qd_{q,W}-m))$ and uses the printed bound with $\kappa$; with $\kappa_{\mathrm{eff}}$ that step does not go through as printed. The statement of Theorem 10.3 is not affected.
--
--   Differences from the source:
--   - correction: Θ(r²·E_i ε_i·M/(κ·(η_q d_{q,W} − m))) → K₀·r²·E_j ε_j·M/(κ_eff·(η_q d_{q,W} − m)) with κ_eff = min{κ, (1 − ε)M/(η_q d_{q,W} − m)}; reason: consequence of the corrected Lemma 8.8: the proof's step (8) gives Σ_bad|α|² ≤ ε_k M/(κ_eff(η_q d_{q,W} − m)); the printed bound tends to 0 as κ grows while the left side does not depend on κ; the two agree when κ(η_q d_{q,W} − m) ≤ (1 − ε)M
--   - correction: Q_i for i ∈ {0, …, n}; Q_n → i ∈ {0, …, r}; Q_r with r = M/m; reason: typo: the conclusion defines r = M/m and the proof of Theorem 10.3 writes Q_r
--   - encoding: the denominator η_q d_{q,W} − m → hypotheses d_{q,W} = d ∈ ℕ and m < η_q d; reason: the bound is undefined for a non-positive or infinite denominator; (10) gives η_q d_q ≥ 2m; d_{q,W} = ∞ only for codes without logical qubits, where every Q_i is the same constant phase
--   - reading: ε_i bounds the rejection probability of the validity test in the i-th iteration; E_i ε_i → for j ∈ {0, …, r}, ε_j bounds the rejection probability of the check of Definition 8.7 at step j (j = 0: before round 1 with I = [M]) on the state U_j⋯U_1φ; E_j averages over j ∈ {0, …, r}; reason: the checks are run on the state reached by the interaction without earlier checks, as in the proof (PDF 40)
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - encoding: Θ(1) (resp. Θ(·)) upper bound → ∃ K₀ > 0 chosen before all data (code, block size, state, prover, f); reason: the constant is universal; quantifying it first prevents an instance-dependent constant
--   - encoding: operators act on the register T of B_W qubits initialized to |0⟩ (Notation 3.4, eq. (3)) → T is kept implicit: on T = |0⟩ the operator is the diagonal phase (−1)^{f(K E_W D_W(·))} in the basis S_W|w⟩; reason: T starts in |0⟩ and is returned to |0⟩, so the action on the other registers and every norm are unchanged
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, pp. 36-37, PDF 39-40, Lemma 8.10

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 8.10 (pp. 36–37, PDF 39–40), corrected. There is a universal
constant `K₀ > 0` (the `Θ(·)`) such that, in the setting of Section 3 with `r = M/m` blocks and
`η_q d_{q,W} > m`: let `φ` be the state before the global measurement extraction, `U_1, …, U_r`
the joint round unitaries, `φ_j = U_j ⋯ U_1 φ`, and `ε_j` (`j = 0, …, r`) upper bounds on the
probability that the validity check of Definition 8.7 at step `j` (with `I = (jm, M]`) rejects
`φ_j`. Then, with `U_b = U_r ⋯ U_1` and `E_j` the average over `j ∈ {0, …, r}`,
`‖U_b Q_0(|0⟩_T φ) − Q_r U_b(|0⟩_T φ)‖² ≤ K₀ · r² · E_j ε_j · M / (κ_eff (η_q d_{q,W} − m))`,
where `κ_eff = min{κ, (1 − ε)M/(η_q d_{q,W} − m)}` (the printed bound has `κ`; it fails for
`κ(η_q d_{q,W} − m) > (1 − ε)M`). -/
theorem lemma_8_10 :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m →
      ∀ (f : F2Vec C.B → ZMod 2)
        (U : ℕ → Matrix (P × F2Vec C.M × F2Vec C.M) (P × F2Vec C.M × F2Vec C.M) ℂ),
      (∀ k, 1 ≤ k → k ≤ r → IsRoundUnitary m k (U k)) →
      ∀ φ : P × F2Vec C.M × F2Vec C.M → ℂ, nsq φ = 1 →
      ∀ εs : ℕ → ℝ,
      (∀ j ≤ r, validityRej (C.H W) (C.N W) m (fun b => decide (j ≤ b)) (applyRounds U φ j)
        ≤ εs j) →
      ∀ d : ℕ, C.dW W = d → (m : ℝ) < C.ηq * d →
      nsq (applyRounds U (extractQ C W P m 0 f *ᵥ φ) r -
          extractQ C W P m r f *ᵥ applyRounds U φ r) ≤
        K₀ * ((r : ℝ) ^ 2 * ((∑ j ∈ Finset.range (r + 1), εs j) / (r + 1)) * C.M /
          (min C.κ ((1 - C.ε) * C.M / (C.ηq * d - m)) * (C.ηq * d - m))) := by sorry

end QIPCPQMA
