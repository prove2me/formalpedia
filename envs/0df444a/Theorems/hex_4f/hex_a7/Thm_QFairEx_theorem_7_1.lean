-- Prove2me | Theorems.hex_4f.hex_a7.Thm_QFairEx_theorem_7_1
-- name    : QFairEx.theorem_7_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-30T19:16:10.183927+00:00
-- url     : https://prove2.me/theorems/4fa71581-55da-5859-99bc-c9b046d59390
-- title:
--   Theorem 7.1 — simulation security of the fair-exchange protocol with a classical trusted party with quantum storage
-- statement:
--   **Theorem 7.1 (Simulation security).** "Under the model and trusted-resource assumptions of Section 6.1, and for a code satisfying Definition 3.16, the simulator of Protocol 7.2 satisfies the simulation-security clause of Definition 5.2."
--
--   **Formal statement.** Let $\kappa$ be the security parameter, $\mathsf{QECC}$ a code satisfying Definition 3.16 for $\kappa$, and $\mathsf{Ver}_0,\mathsf{Ver}_1$ well-formed compiled verification circuits in the supported form of Section 6.2 that implement projective verifications $\{\Pi_0,I-\Pi_0\}$, $\{\Pi_1,I-\Pi_1\}$ in the sense of Lemma 6.5. Let $\Pi_{FE}$ be the protocol of Protocol 6.10 with the trusted inventory of Section 6.1, and let $m_0,m_1$ be the numbers of measurement instructions of the two circuits. Then for each $h\in\{0,1\}$, every adversary $A$ controlling $P_{1-h}$ with an arbitrary finite auxiliary register $E$ (arbitrary quantum operations in every round, rushing), the simulator $\mathsf{Sim}_A$ of Protocol 7.2 is a valid simulator of the ideal world of Figure 5.1, and for every joint input state $\rho_{I_0I_1E}$
--   $$\tfrac12\Big\|\mathrm{REAL}^h_{\Pi_{FE},A}(\kappa,\rho)-\mathrm{IDEAL}^h_{\mathsf{Sim}_A}(\kappa,\rho)\Big\|_1\;\le\;(m_0+m_1+2)\,e^{-2\kappa/15}+(m_0+m_1+1)\,2^{1-\kappa}.$$
--   This is the bound obtained at the end of the paper's proof of Theorem 7.1; it is negligible because $m_0,m_1$ are polynomial in $\kappa$.
--
--   **Reading notes.**
--   - The inequality is stated for each fixed $\kappa$, with the explicit bound of the proof instead of "a negligible function".
--   - The compiled circuits are any well-formed circuits of the form of Section 6.2 satisfying the identity of Lemma 6.5; circuits produced by the paper's compiler satisfy it.
--   - $\mathrm{REAL}$ and $\mathrm{IDEAL}$ are joint states on $O_hO_A$; both are block diagonal in the decision $d_h$, and the trace norm is the sum over the two decisions.
--   - The simulator's running time (polynomial in that of $A$) is visible from its definition and is not part of the formal statement.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), Theorem 7.1 (p.44) and its proof (p.62, the final bound); Definition 5.2 (pp.31–32), Definition 3.16 (p.17), §6.1 (p.33), Protocol 6.10 (pp.42–43), Protocol 7.2 (pp.44–45), Lemma 6.5 (p.35)

import Mathlib
import Definitions.hex_65.hex_76.Def_QFairEx_Simulator

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)

theorem theorem_7_1 (κ : ℕ) (Q : Code) (hQ : Q.IsValid κ) (n : Bool → ℕ)
    (V : (p : Bool) → CompiledCircuit (n p)) (hV : ∀ p, (V p).WellFormed)
    (Ver : VerifierPair (n false) (n true)) (hVer : Ver.IsValid)
    (h0 : (V false).Implements Ver.proj0) (h1 : (V true).Implements Ver.proj1)
    (ε : Type) [Fintype ε] [DecidableEq ε] :
    (∀ A : (fairExchange κ Q V).Adversary1 ε, A.IsValid →
      (simulator1 κ Q V A).IsValid ∧
      ∀ ρ : Matrix (Bits (n false) × Bits (n true) × ε) (Bits (n false) × Bits (n true) × ε) ℂ,
        IsDensityOp ρ →
        simError0 (fairExchange κ Q V) Ver A (simulator1 κ Q V A) ρ ≤
          (((V false).numMeas : ℝ) + (V true).numMeas + 2) * Real.exp (-(2 * (κ : ℝ)) / 15) +
            (((V false).numMeas : ℝ) + (V true).numMeas + 1) * (2 : ℝ) ^ (1 - (κ : ℝ))) ∧
    (∀ A : (fairExchange κ Q V).Adversary0 ε, A.IsValid →
      (simulator0 κ Q V A).IsValid ∧
      ∀ ρ : Matrix (Bits (n false) × Bits (n true) × ε) (Bits (n false) × Bits (n true) × ε) ℂ,
        IsDensityOp ρ →
        simError1 (fairExchange κ Q V) Ver A (simulator0 κ Q V A) ρ ≤
          (((V false).numMeas : ℝ) + (V true).numMeas + 2) * Real.exp (-(2 * (κ : ℝ)) / 15) +
            (((V false).numMeas : ℝ) + (V true).numMeas + 1) * (2 : ℝ) ^ (1 - (κ : ℝ))) := by sorry

end QFairEx
