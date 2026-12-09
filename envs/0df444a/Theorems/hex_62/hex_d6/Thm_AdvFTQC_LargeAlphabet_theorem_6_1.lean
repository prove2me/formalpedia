-- Prove2me | Theorems.hex_62.hex_d6.Thm_AdvFTQC_LargeAlphabet_theorem_6_1
-- name    : AdvFTQC.LargeAlphabet.theorem_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:04:22.297735+00:00
-- url     : https://prove2.me/theorems/62d6dc8c-fa84-5a7f-b199-0156cfe698d2
-- title:
--   Theorem 6.1 — fault tolerance over large alphabets: codes $C(q,u,n,k,K)=[[n^u,|K|,\ge(n/8)^u]]_q$ and mending fault-tolerant gadgets for every logical circuit
-- statement:
--   For every $u,n,k\in\mathbb N$ with $u\ge4$, $n\ge8$, $k\le n/8$, every $q=q_0^{\prod_{i\in[u]}n'_i}$ with $q_0\ge n$ a prime power and each $n'_i\ge n$ an integer, and every subset $K\subseteq[k]^u$, there is a CSS non-subsystem code $C(q,u,n,k,K)$ with associated encoding map $\mathrm{Enc}_{C(q,u,n,k,K)}$ which satisfy the following properties. Below, for $i\in\mathbb N$ let $d_i=d_i(n)=(n/8)^i$.
--   1. $C(q,u,n,k,K)$ is a $[[n^u,|K|,\ge d_u]]_q$ code with logical qudits labelled by the set $K$.
--   2. Let $\bar\lambda_{\rm run}=\bar\lambda_{\rm run}(u,n)=\dfrac{d_{u-2}}{2^{12+4u}\cdot u^2n^9\cdot\mu(u,n,d_1)}$ (43), where $\mu(u,n,d_1)$ is the filling constant of Proposition 3.3. For every $\lambda_{\rm run}\in[0,\bar\lambda_{\rm run}]$ let $\lambda_{\min}=\eta_{\min}\lambda_{\rm run}$ for $\eta_{\min}=2^{8+2u}u^2n^5\mu(u,n,d_1)$, and $\lambda_{\max}=d_{u-2}/4$ (44). Then for every quantum circuit $\bar{\mathcal Q}=(\bar{\mathcal Q}_1,\dots,\bar{\mathcal Q}_{\bar T};K_{\rm in},K_{\rm out})$ acting on $q$-dimensional qudits labelled by $K_{[3]}:=K_1\sqcup K_2\sqcup K_3$, $K_b=[k]^u$, using time $\bar T$ and gate set $\mathcal G=\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*,CF_*\}$, for $\alpha\in\{\rm in,out\}$ and $b\in[3]$ let $K_{\alpha,b}=K_\alpha\cap K_b$ and
--   $D_{{\rm in},b}=(C(q,u,n,k,K_{{\rm in},b}),\mathrm{Enc},2^{[n]^u}|_{\ge\lambda_{\max}})$, $D_{{\rm out},b}=(C(q,u,n,k,K_{{\rm out},b}),\mathrm{Enc},2^{[n]^u}|_{\ge\lambda_{\min}})$ if $K_{\alpha,b}\ne\emptyset$, and $D_{\alpha,b}=\emptyset$ if $K_{\alpha,b}=\emptyset$. Then there is a mending fault-tolerant gadget $(\mathcal Q,\mathcal E_{\rm run}=2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in}=D_{{\rm in},1}\sqcup D_{{\rm in},2}\sqcup D_{{\rm in},3},D_{\rm out}=D_{{\rm out},1}\sqcup D_{{\rm out},2}\sqcup D_{{\rm out},3})$ for $\bar{\mathcal Q}[*](\cdot)$ (the set of postselected circuits $\bar{\mathcal Q}[\bar\zeta]$), where $\mathcal Q$ is a quantum circuit using space $|N'|\le O(n)^u$, time $T\le O(\bar T\cdot u^4n^2\log^2n)$ and gate set $\mathcal G$. Furthermore, $\mathcal Q$ does not depend on the choice of $\lambda_{\rm run}$.
--
--   **Formalization Note** A constant $C>0$ depending only on $\eta$ (chosen right after $\eta$) gives $|N'|\le(Cn)^u$ and $T\le C\bar T u^4n^2\log^2n$ (natural logarithm; $n\ge8$). The codes are a function $K\mapsto C(q,u,n,k,K)$ (`Ccode`), each an encoded code on $[n]^u$ with logical qudits $K$ and no gauge qudits; Item 1 is non-subsystem, CSS encoding map and distance $\ge(n/8)^u$. $\mathcal Q$ is chosen before $\lambda_{\rm run}$. $K_{\rm in},K_{\rm out}$ are finsets of $K_{[3]}=[3]\times[k]^u$ and $\bar{\mathcal Q}$'s input/output embeddings are the inclusions. $D_{\rm in},D_{\rm out}$ are `famCode` (the union over the blocks with $K_{\alpha,b}\ne\emptyset$, logical qudits $K_\alpha$). At $\lambda_{\rm run}=0$, $\lambda_{\min}=0$ and $2^{[n]^u}|_{\ge0}$ contains $\emptyset$, so the claim there is about the zero fault only (the paper's convention for $|E|\ge\lambda$).
--
--   Differences from the source:
--   - reading: µ(u, n, d_1), the filling constant of Proposition 3.3 with its absolute exponent η → µ(u, n, d_1) = (u n (n/d_1)^u)^η with d_1 = n/8 real, for every η > 0 with HasFillingBound η; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III and IV)
--   - encoding: |N'| ≤ O(n)^u, T ≤ O(T̄ · u⁴ n² log² n) → ∃ C > 0 (after η, before all other quantifiers) with |N'| ≤ (Cn)^u and T ≤ C T̄ u⁴ n² (log n)²; reason: constant uniform in all parameters except the absolute exponent η
--   - encoding: a CSS non-subsystem code C(q, u, n, k, K) with encoding map, for every K ⊆ [k]^u → ∃ Ccode : ∀ K, EncodedCode F (Fin u → Fin n) ↥K Empty, chosen after the exponent η and before the circuit; reason: the same codes serve both items and every circuit; η is an absolute constant of Proposition 3.3
--   - reading: Q does not depend on the choice of λ_run → ∃ Q before ∀ λ_run ∈ [0, λ̄_run]; reason: literal reading
--   - encoding: D_{α,b} = ∅ if K_{α,b} = ∅ and D_α = D_{α,1} ⊔ D_{α,2} ⊔ D_{α,3} → famCode: the disjoint union over the blocks with K_{α,b} ≠ ∅, logical qudits K_α; reason: the trivial code ∅ (n = k = 0) contributes nothing to a disjoint union
--   - reading: every quantum circuit Q̄ = (Q̄_1, …, Q̄_T̄; K_in, K_out) on K_[3] using gate set G → Qbar : Circuit on Fin 3 × (Fin u → Fin k) with inputs/outputs the finsets K_in, K_out (inclusions), IsWellFormed and UsesGateSet IsGateG; reason: Definition 3.18's quantum circuits
--   - encoding: a quantum circuit Q using space |N'| and time T → existential finite qudit type N', postselection coordinates M, time T : ℕ and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for 'there is a circuit' (as in missions I-IV)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Theorem 6.1, p. 65

import Mathlib
import Definitions.hex_a0.hex_f9.Def_AdvFTQC_LargeAlphabet_WorkingCodes

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.LargeAlphabet

/-- **Theorem 6.1** (fault tolerance over large alphabets; arXiv:2608.16857v2, p. 65). Let `η > 0` be
an exponent for which Proposition 3.3 holds and `µ(u, n, d)` its filling constant. There is a
constant `C` (depending only on `η`) such that the following holds. For every `u, n, k ∈ ℕ` with
`u ≥ 4`, `n ≥ 8`, `k ≤ n/8`, every `q = q₀^{∏_{i ∈ [u]} n'_i}` with `q₀ ≥ n` a prime power and each `n'_i ≥ n` an
integer (`F` a finite field with `q` elements), and every subset `K ⊆ [k]^u`, there is a CSS
non-subsystem code `C(q, u, n, k, K)` with associated (CSS) encoding map `Enc_{C(q,u,n,k,K)}` such
that, with `d_i = (n/8)^i`:
1. `C(q, u, n, k, K)` is a `[[n^u, |K|, ≥ d_u]]_q` code with logical qudits labelled by `K`;
2. let `λ̄_run = d_{u−2} / (2^{12+4u} u² n⁹ µ(u, n, d_1))` (43),
   `λ_min = η_min λ_run` with `η_min = 2^{8+2u} u² n⁵ µ(u, n, d_1)` and `λ_max = d_{u−2}/4` (44). For
   every quantum circuit `Q̄ = (Q̄_1, …, Q̄_{T̄}; K_in, K_out)` on the qudits
   `K_{[3]} = K_1 ⊔ K_2 ⊔ K_3`, `K_b = [k]^u`, using time `T̄` and gate set
   `G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}`, let `K_{α,b} = K_α ∩ K_b` and
   `D_{in,b} = (C(q, u, n, k, K_{in,b}), Enc, 2^{[n]^u}|_{≥λ_max})`,
   `D_{out,b} = (C(q, u, n, k, K_{out,b}), Enc, 2^{[n]^u}|_{≥λ_min})` if `K_{α,b} ≠ ∅` and
   `D_{α,b} = ∅` otherwise. Then there is a quantum circuit `Q` using space `|N'| ≤ (Cn)^u`, time
   `T ≤ C · T̄ · u⁴ n² log² n` and gate set `G`, which does not depend on `λ_run`, such that for every
   `λ_run ∈ [0, λ̄_run]`, `(Q, E_run = 2^{N'}|^{⊔T}_{≥λ_run}, D_in = D_{in,1} ⊔ D_{in,2} ⊔ D_{in,3},
   D_out = D_{out,1} ⊔ D_{out,2} ⊔ D_{out,3})` is a mending fault-tolerant gadget for the set
   `Q̄[*](·) = {Q̄[ζ̄](·) : ζ̄}` of postselected superoperators of `Q̄`. -/
theorem theorem_6_1 : ∀ (η : ℝ), 0 < η → HasFillingBound η → ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      (u n k : ℕ), 4 ≤ u → 8 ≤ n → 8 * k ≤ n →
    ∀ (q₀ : ℕ), IsPrimePow q₀ → n ≤ q₀ →
    ∀ (n' : Fin u → ℕ), (∀ i, n ≤ n' i) → Fintype.card F = q₀ ^ ∏ i, n' i →
    ∃ Ccode : ∀ K : Finset (Fin u → Fin k), EncodedCode F (Fin u → Fin n) ↥K Empty,
      -- Item 1
      (∀ K : Finset (Fin u → Fin k),
        (Ccode K).toCSSCode.IsNonSubsystem ∧ (Ccode K).IsCSSEncoding ∧
          ENNReal.ofReal (dPar n u) ≤ (((Ccode K).dist : ℕ∞) : ℝ≥0∞)) ∧
      -- Item 2
      ∀ (Kin Kout : Finset (Fin 3 × (Fin u → Fin k))) (M : Type) (Tbar : ℕ)
        (Qbar : Circuit F (Fin 3 × (Fin u → Fin k)) ↥Kin ↥Kout M Tbar),
        Qbar.inE = Function.Embedding.subtype _ → Qbar.outE = Function.Embedding.subtype _ →
        Qbar.IsWellFormed → Qbar.UsesGateSet IsGateG →
        ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M' : Type) (T : ℕ)
          (Q : Circuit F N' (Σ _ : {b // presOf Kin b = true}, Fin u → Fin n)
            (Σ _ : {b // presOf Kout b = true}, Fin u → Fin n) M' T),
          Q.UsesGateSet IsGateG ∧ (Fintype.card N' : ℝ) ≤ (C * n) ^ u ∧
          (T : ℝ) ≤ C * Tbar * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * Real.log n ^ 2 ∧
          ∀ lamRun : ℝ, 0 ≤ lamRun → lamRun ≤ lamBarRun η u n →
            IsMending Q (badPow (atLeast (allSubsets N') lamRun) T)
              (famCode Ccode (presOf Kin) Kin fun _ => lamMax u n)
              (famCode Ccode (presOf Kout) Kout fun _ => lamMin η u n lamRun)
              {O | ∃ ζ, O = Qbar.postRun ζ} := by sorry

end AdvFTQC.LargeAlphabet
