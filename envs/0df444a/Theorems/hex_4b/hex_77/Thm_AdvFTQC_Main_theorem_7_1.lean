-- Prove2me | Theorems.hex_4b.hex_77.Thm_AdvFTQC_Main_theorem_7_1
-- name    : AdvFTQC.Main.theorem_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:02:01.959206+00:00
-- url     : https://prove2.me/theorems/4b77e2ff-1ab0-5f60-8f8a-27fcf27f5f6f
-- title:
--   Theorem 7.1 — fault tolerance over $r$-dimensional qudits against $2^{-2^{\eta_{\rm gap}+O(1)}\sqrt{\log|\bar N|}}M|\bar N|$ adversarial corruptions (corrected: $\mathcal E_{\rm run}$ per time step)
-- statement:
--   There are absolute constants $c$ and $C>0$ such that the following holds; all logarithms are base 2. For every prime power $r$ and every $0<\epsilon<1/8$ there is $\bar N_0=\bar N_0(r,\epsilon)\ge0$ such that the following holds for every set $\bar N$ with $|\bar N|\ge\bar N_0$.
--
--   **Codes.** There are an integer $M=M(r,\epsilon,\bar N)\le|\bar N|^{4+2^9\epsilon}$, a length $n=n(r,\epsilon,\bar N)$, and for every subset $K\subseteq\bar N$ a CSS non-subsystem code $C(r,\epsilon,K,\bar N)$ with CSS encoding map $\mathrm{Enc}_{C(r,\epsilon,K,\bar N)}$. They satisfy:
--
--   1. $C(r,\epsilon,K,\bar N)$ is an $[[n,k=|K|,d]]_r$ code with logical qudits labelled by $K$, where $n\le2^{32\sqrt{\log|\bar N|}}\cdot M\cdot|\bar N|$ and $d\ge2^{-2^9\sqrt{\log|\bar N|}}\cdot M\cdot|\bar N|$.
--   2. For every $\eta_{\rm gap}\ge0$ there are thresholds $\lambda_{\rm in}$, $\lambda_{\rm run}$, $\lambda_{\rm out}$, each depending on $(r,\epsilon,\eta_{\rm gap},\bar N)$, with
--      * $\lambda_{\rm in}\ge2^{-2^{11}\sqrt{\log|\bar N|}}\cdot M\cdot|\bar N|$,
--      * $\lambda_{\rm run}\ge2^{-2^{\eta_{\rm gap}+c}\sqrt{\log|\bar N|}}\cdot M\cdot|\bar N|$,
--      * $\lambda_{\rm out}\le2^{-2^{\eta_{\rm gap}+62}\sqrt{\log|\bar N|}}\cdot M\cdot|\bar N|$,
--
--      such that the following holds for every quantum circuit $\bar{\mathcal Q}=(\bar{\mathcal Q}_1,\dots,\bar{\mathcal Q}_{\bar T};K_{\rm in},K_{\rm out})$ on $r$-dimensional qudits labelled by $\bar N$ that uses time $\bar T$ and gate set $\mathcal G=\{H^*,X^*,Z^*,CX^*,CCX^*,\mathrm{Init}_*,CF_*\}$. Let
--      * $D_{\rm in}=(C(r,\epsilon,K_{\rm in},\bar N),\mathrm{Enc},2^{[n]}|_{\ge\lambda_{\rm in}})$,
--      * $D_{\rm out}=(C(r,\epsilon,K_{\rm out},\bar N),\mathrm{Enc},2^{[n]}|_{\ge\lambda_{\rm out}})$.
--
--      Then there is a fault-tolerant gadget $(\mathcal Q,\mathcal E_{\rm run}=2^N|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in},D_{\rm out})$ for $\bar{\mathcal Q}[*](\cdot)$. Here $\mathcal Q$ is a quantum circuit using:
--      * space $|N|\le2^{C\sqrt{\log|\bar N|}}\cdot M\cdot|\bar N|$;
--      * time $T\le2^{2^9\sqrt{\log|\bar N|}}\cdot\bar T$;
--      * gate set $\mathcal G$.
--
--   Differences from the source:
--   - correction: E_run = 2^N|_{≥λ_run} → E_run = 2^N|^{⊔T}_{≥λ_run} (badPow): fewer than λ_run corrupted qudits at each time step; reason: Definition 3.27 needs a family of subsets of N × [T], which 2^N|_{≥λ_run} is not; the proof obtains the gadget (Q, E_run = 2^N|^{⊔T}_{≥λ_run}, D⁰_in, D⁰_out) from Lemma 7.19 and keeps it (pp. 120, 123), and the abstract, Section 1 and Theorem 6.1 bound corruptions per time step; the total-budget reading 2^{N×[T]}|_{≥λ_run} is weaker and not what the proof shows
--   - reading: "For every r, ϵ, η_gap there exists N̄₀ = N̄₀(r, ϵ)" with C(r, ϵ, K, N̄), M(r, ϵ, N̄), n(r, ϵ, N̄), λ_α(r, ϵ, η_gap, N̄) → ∀ r ϵ ∃ N̄₀ ∀ N̄ ∃ M, n and the codes C(K) for all K, then ∀ η_gap ∃ λ_in, λ_run, λ_out, then ∀ K_in K_out Q̄ ∃ Q; reason: the arguments the paper writes for each object fix what it may depend on; the proof's codes and M do not depend on η_gap (pp. 117-122), and the λ's do not depend on the circuit
--   - encoding: O(1) in λ_run's exponent and O(·) in |N| ≤ 2^{O(√log|N̄|)} M |N̄| → absolute constants c and C > 0, chosen before r, ϵ, η_gap and N̄; reason: the proof gives absolute constants (Equations (115) and (117): 2(max{ξ_run, ξ_min} + 2^{η_gap+64} + 32ξ + 1) ≤ 2^{η_gap + c}, and the constants of Theorem 6.1 and Corollary 7.18)
--   - encoding: prime power r, [[n, k = |K|, d]]_r with logical qudits labelled by K, integer M, logarithms → a finite field F (r = |F|); EncodedCode F V ↥K Empty with card V = n the same for all K, IsNonSubsystem, IsCSSEncoding, dim = |K|, ENNReal.ofReal(bound) ≤ dist (ℕ∞); M : ℕ; Real.logb 2 and Real.sqrt; reason: Definitions 3.8 and 3.10; M = 2^{Σ v(i)} ≥ 1 in the proof; the paper's logarithms are base 2 (p. 116)
--   - encoding: decorated codes D_α = (C, Enc, 2^{[n]}|_{≥λ_α}) (non-subsystem: Γ trivial) → ⟨C(K_α), {1}, atLeast (allSubsets V) λ_α⟩; reason: Definition 3.23 ("if k' = 0, Γ is trivial")
--   - reading: d = d(r, ϵ, N̄) in "[[n, k = |K|, d]]_r", written without K → d(r, ϵ, N̄) ≤ dist C(r, ϵ, K, N̄) for every K ⊆ N̄ (a lower bound uniform in K); reason: the actual distance of the subcode may depend on K, the proof shows only dist C(r, ϵ, K, N̄) ≥ d₀ ≥ the stated bound (Eq. (119), p. 123); an exact K-independent distance is not claimed
--   - encoding: quantum circuit (Q̄_1, …, Q̄_T̄; K_in, K_out) on qudits labelled by N̄, postselections ζ → Circuit on a finite type with inputs and outputs Finsets K_in, K_out embedded as subtypes, postselection vectors ζ ∈ C^M, Q̄[∗](·) = postRuns; reason: the circuit formalism of mission I (Definition 3.18); the same circuits
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Theorem 7.1, pp. 81-82 (restated p. 115, proved pp. 115-123)

import Mathlib
import Definitions.hex_31.hex_eb.Def_AdvFTQC_Main_FieldExt
import Definitions.hex_6f.hex_a9.Def_AdvFTQC_Main_FaultTolerance

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.Main

/-- **Theorem 7.1** (fault-tolerant quantum computation with adversarial errors;
arXiv:2608.16857v2, p. 81). There are absolute constants `c` (the `O(1)` in the exponent of `λ_run`)
and `C > 0` (the `O(·)` in the space bound) such that the following holds. For every prime power
`r` (`F = F_r`), every `0 < ϵ < 1/8` there is `N̄₀ = N̄₀(r, ϵ)` such that for every set `N̄` of size
`|N̄| ≥ N̄₀` there are an integer `M = M(r, ϵ, N̄) ≤ |N̄|^{4 + 2^9 ϵ}`, a length `n = n(r, ϵ, N̄)` and, for
every subset `K ⊆ N̄`, a CSS non-subsystem code `C(r, ϵ, K, N̄)` with CSS encoding map
`Enc_{C(r,ϵ,K,N̄)}` such that (all logarithms base 2):
1. `C(r, ϵ, K, N̄)` is an `[[n, k = |K|, d]]_r` code with logical qudits labelled by `K`, where
   `n ≤ 2^{32 √(log |N̄|)} · M · |N̄|` and `d ≥ 2^{−2^9 √(log |N̄|)} · M · |N̄|`.
2. For every `η_gap ≥ 0` there are `λ_in = λ_in(r, ϵ, η_gap, N̄) ≥ 2^{−2^{11} √(log |N̄|)} · M · |N̄|`,
   `λ_run = λ_run(r, ϵ, η_gap, N̄) ≥ 2^{−2^{η_gap + c} √(log |N̄|)} · M · |N̄|` and
   `λ_out = λ_out(r, ϵ, η_gap, N̄) ≤ 2^{−2^{η_gap + 62} √(log |N̄|)} · M · |N̄|` such that for every
   quantum circuit `Q̄ = (Q̄_1, …, Q̄_{T̄}; K_in, K_out)` acting on `r`-dimensional qudits labelled by `N̄`,
   using time `T̄` and gate set `G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}`, letting
   `D_in = (C(r, ϵ, K_in, N̄), Enc, 2^{[n]}|_{≥λ_in})` and
   `D_out = (C(r, ϵ, K_out, N̄), Enc, 2^{[n]}|_{≥λ_out})`, there is a fault-tolerant gadget
   `(Q, E_run = 2^N|^{⊔T}_{≥λ_run}, D_in, D_out)` for `Q̄[∗](·)`, where `Q` is a quantum circuit using
   space `|N| ≤ 2^{C √(log |N̄|)} · M · |N̄|`, time `T ≤ 2^{2^9 √(log |N̄|)} · T̄` and gate set `G`.

`E_run` bounds the corrupted qudits at each time step (`^{⊔T}`, as in the proof, pp. 120-123); the
page prints `2^N|_{≥λ_run}`. -/
theorem theorem_7_1 : ∃ c C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (ε : ℝ), 0 < ε → ε < 1 / 8 →
    ∃ N0 : ℕ, ∀ (Nb : Type) [Fintype Nb] [DecidableEq Nb], N0 ≤ Fintype.card Nb →
    ∃ M : ℕ, (M : ℝ) ≤ (Fintype.card Nb : ℝ) ^ (4 + 2 ^ 9 * ε) ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Cc : ∀ K : Finset Nb, EncodedCode F V ↥K Empty),
      -- Item 1
      (Fintype.card V : ℝ) ≤
        (2 : ℝ) ^ (32 * Real.sqrt (Real.logb 2 (Fintype.card Nb))) * M * Fintype.card Nb ∧
      (∀ K : Finset Nb, (Cc K).toCSSCode.IsNonSubsystem ∧ (Cc K).IsCSSEncoding ∧
        (Cc K).toCSSCode.dim = K.card ∧
        ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ) ^ 9 * Real.sqrt (Real.logb 2 (Fintype.card Nb))) * M *
          Fintype.card Nb) ≤ (((Cc K).toCSSCode.dist : ℕ∞) : ℝ≥0∞)) ∧
      -- Item 2
      ∀ ηgap : ℝ, 0 ≤ ηgap →
      ∃ lamIn lamRun lamOut : ℝ,
        (2 : ℝ) ^ (-(2 : ℝ) ^ 11 * Real.sqrt (Real.logb 2 (Fintype.card Nb))) * M * Fintype.card Nb ≤
          lamIn ∧
        (2 : ℝ) ^ (-(2 : ℝ) ^ (ηgap + c) * Real.sqrt (Real.logb 2 (Fintype.card Nb))) * M *
          Fintype.card Nb ≤ lamRun ∧
        lamOut ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (ηgap + 62) * Real.sqrt (Real.logb 2 (Fintype.card Nb))) * M *
          Fintype.card Nb ∧
        ∀ (Kin Kout : Finset Nb) (Mb : Type) (Tb : ℕ) (Qb : Circuit F Nb ↥Kin ↥Kout Mb Tb),
          Qb.inE = Function.Embedding.subtype _ → Qb.outE = Function.Embedding.subtype _ →
          Qb.IsWellFormed → Qb.UsesGateSet IsGateG →
          ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (MQ : Type) (T : ℕ)
            (Q : Circuit F N V V MQ T),
            Q.UsesGateSet IsGateG ∧
            (Fintype.card N : ℝ) ≤
              (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 (Fintype.card Nb))) * M * Fintype.card Nb ∧
            (T : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 9 * Real.sqrt (Real.logb 2 (Fintype.card Nb))) * Tb ∧
            IsFTGadget Q (AdvFTQC.ErrorCorrection.badPow (AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets N) lamRun) T)
              ⟨Cc Kin, {1}, AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets V) lamIn⟩
              ⟨Cc Kout, {1}, AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets V) lamOut⟩
              Qb.postRuns := by sorry

end AdvFTQC.Main
