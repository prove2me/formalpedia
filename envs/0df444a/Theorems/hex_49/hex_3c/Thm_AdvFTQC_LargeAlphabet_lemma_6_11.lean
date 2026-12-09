-- Prove2me | Theorems.hex_49.hex_3c.Thm_AdvFTQC_LargeAlphabet_lemma_6_11
-- name    : AdvFTQC.LargeAlphabet.lemma_6_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:38.137735+00:00
-- url     : https://prove2.me/theorems/493c0bab-cd11-559d-9835-d10e386a498c
-- title:
--   Lemma 6.11 — compilation of any logical circuit on $K_{[3]}$ into hypercube-transversal layers on $\bar b=2\cdot4^u$ blocks (corrected: $\log k\to\lceil\log_2k\rceil+1$)
-- statement:
--   There is an absolute constant $C$ such that: for $u,k\in\mathbb N$ with $u\ge4$, let $\bar{\mathcal Q}=(\bar{\mathcal Q}_1,\dots,\bar{\mathcal Q}_{\bar T};K_{\rm in},K_{\rm out})$ be a quantum circuit acting on $3k^u$ qudits labelled by $K_{[3]}=K_1\sqcup K_2\sqcup K_3$, $K_b=[k]^u$, using time $\bar T$ and gate set $\mathcal G=\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*,CF_*\}$. Let $\bar b=2\cdot4^u$. Then there is a quantum circuit $\bar{\mathcal Q}'=(\bar{\mathcal Q}'_1,\dots,\bar{\mathcal Q}'_{\bar T'};K_{\rm in},K_{\rm out})$ acting on the $\bar bk^u$ qudits $K_{[\bar b]}=K_1\sqcup\dots\sqcup K_{\bar b}$ (not required to initialize the qudits outside $K_{\rm in}$, footnote 21), using time $\bar T'\le C\,\bar T\,(u(\lceil\log_2k\rceil+1))^2$ and gate set $\mathcal G$, with the same spaces of postselected superoperators $\mathrm{span}_{\mathbb C}\{\bar{\mathcal Q}'[*](\cdot)\}=\mathrm{span}_{\mathbb C}\{\bar{\mathcal Q}[*](\cdot)\}$ mapping $\mathbb C^{\mathbb F_q^{K_{\rm in}}\times\mathbb F_q^{K_{\rm in}}}\to\mathbb C^{\mathbb F_q^{K_{\rm out}}\times\mathbb F_q^{K_{\rm out}}}$; in particular the unpostselected channels are equal, $\bar{\mathcal Q}'(\cdot)=\bar{\mathcal Q}(\cdot)$. Furthermore, every $\bar{\mathcal Q}'_t$ either consists entirely of $X_*$ gates, entirely of $Z_*$ gates, or else entirely of calls to a single gate $G\in\mathcal G$ such that:
--   1. if $G\in\{H_*,CX_*,CCX_*,\mathrm{Init}_*\}$, then for some $i\in[u]$ all calls to $G$ in $\bar{\mathcal Q}'_t$ come as transversal applications to sets $K_b|_{i\to j}$ for arbitrary $b\in[\bar b]$, $j\in[k]$;
--   2. if $G\in CF_*$, then for some $B\subseteq[\bar b]$, $G=CF_{\alpha,f}$ for some $\alpha\in\{X,Z\}$ and $f:\mathbb F_q^{K_B}\to\mathbb F_q^{K_B}$, applied to the qudits $K_B=\bigsqcup_{b\in B}K_b$: $\bar{\mathcal Q}'_t=G\otimes I_{K_{[\bar b]}\setminus K_B}$.
--
--   **Formalization Note** $K_{\rm in},K_{\rm out}$ are finite types embedded in $K_{[3]}$ (`Qbar.inE`, `Qbar.outE`); $\bar{\mathcal Q}'$ has the same embeddings composed with $K_{[3]}\subseteq K_{[\bar b]}$ (`emb3`). $\bar{\mathcal Q}[*](\cdot)$ is the set of `Qbar.postRun ζ`, and $\bar{\mathcal Q}(\cdot)$ is `postRun` at $\zeta=\vec1$. "Quantum circuit" for $\bar{\mathcal Q}$ includes Definition 3.18's first-step initialization (`IsWellFormed`); "uses gate set $\mathcal G$" is `UsesGateSet IsGateG`, and the transversal structure is `HasTransversalStructure` (which includes using $\mathcal G$).
--
--   Differences from the source:
--   - correction: T̄' ≤ O(T̄ · (u log k)²) → T̄' ≤ C · T̄ · (u (⌈log₂ k⌉ + 1))²; reason: at k = 1 the printed bound is 0 although the circuit must act (counterexample in DISPROOF.md: u = 4, k = 1, T̄ = 1, Q̄ applying X to one qudit, K_in = K_out = K_[3]; any Q̄' with T̄' = 0 computes the identity). The proof's bound is O(T̄ (su)²) with s = ⌈log₂ k⌉ + 1 (p. 70-71), which is O(T̄ (u log k)²) for k ≥ 2; only k ≤ 1 changes
--   - encoding: O(·) with an implicit constant → ∃ C > 0 before all other quantifiers; reason: uniform constant
--   - reading: Q̄(·) of Definition 3.18 with an arbitrary initial state ρ' on N ∖ N_in → postRun with ρ' = |0⟩⟨0|; reason: Definition 3.18 and footnote 11 make Q(·) independent of ρ' for the paper's circuits; the qudits K_{[b̄]} ∖ K_in of Q̄' start in |0⟩, as the logical inputs prepared in Lemma 6.19 and Theorem 6.1
--   - reading: 'in particular the unpostselected channels Q̄'(·) = Q̄(·) are equal' → a separate conjunct postRun Q̄' 1⃗ = postRun Q̄ 1⃗; reason: the source states it as a consequence; it is stated explicitly
--   - encoding: K_in, K_out ⊆ K_[3] → finite types I, O with embeddings into K_[3] (Circuit.inE, outE); reason: Definition 3.27's identifications of N_in, N_out
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 6.11, p. 69

import Mathlib
import Definitions.hex_dc.hex_7a.Def_AdvFTQC_LargeAlphabet_Compilation

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-- **Lemma 6.11** (logical circuit compilation; arXiv:2608.16857v2, p. 69). There is an absolute
constant `C` such that the following holds. For `u, k ∈ ℕ` with `u ≥ 4`, let
`Q̄ = (Q̄_1, …, Q̄_{T̄}; K_in, K_out)` be a quantum circuit acting on the `3k^u` qudits
`K_{[3]} = K_1 ⊔ K_2 ⊔ K_3`, `K_b = [k]^u`, using time `T̄` and gate set
`G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}`. Let `b̄ = 2 · 4^u`. Then there is a quantum circuit
`Q̄' = (Q̄'_1, …, Q̄'_{T̄'}; K_in, K_out)` acting on the `b̄ k^u` qudits `K_{[b̄]} = K_1 ⊔ ⋯ ⊔ K_{b̄}`
(with `K_{[3]} ⊆ K_{[b̄]}` the first three blocks; `Q̄'` need not initialize the qudits outside
`K_in`), using time `T̄' ≤ C · T̄ · (u (⌈log₂ k⌉ + 1))²` and gate set `G`, with the same spaces of
postselected superoperators `span_ℂ{Q̄'[*](·)} = span_ℂ{Q̄[*](·)}` (maps
`C^{F^{K_in} × F^{K_in}} → C^{F^{K_out} × F^{K_out}}`) and equal unpostselected channels
`Q̄'(·) = Q̄(·)`. Furthermore, every time step `Q̄'_t` has the transversal structure: it consists
entirely of `X*` gates, entirely of `Z*` gates, or entirely of calls to a single gate `G ∈ G` such
that (1) if `G ∈ {H*, CX*, CCX*, Init*}`, then for some `i ∈ [u]` all calls to `G` in `Q̄'_t` come as
transversal applications to sets `K_b|_{i→j}`; (2) if `G ∈ CF*`, then `G = CF_{α,f}` for some
`α ∈ {X, Z}` and `f : F^{K_B} → F^{K_B}` applied to the qudits `K_B = ⊔_{b ∈ B} K_b` of a set
`B ⊆ [b̄]`, `Q̄'_t = G ⊗ I_{K_{[b̄]} ∖ K_B}`. (The paper's `O(T̄ · (u log k)²)` is written with
`⌈log₂ k⌉ + 1`, the proof's `s`, in place of `log k`, which vanishes at `k = 1`.) -/
theorem lemma_6_11 : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u k : ℕ) (hu : 4 ≤ u)
      {I O M : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] (Tbar : ℕ)
      (Qbar : Circuit F (Fin 3 × (Fin u → Fin k)) I O M Tbar),
      Qbar.IsWellFormed → Qbar.UsesGateSet IsGateG →
      ∃ (M' : Type) (T' : ℕ) (Q' : Circuit F (Lg u k) I O M' T'),
        Q'.inE = Qbar.inE.trans (emb3 k hu) ∧ Q'.outE = Qbar.outE.trans (emb3 k hu) ∧
        (T' : ℝ) ≤ C * Tbar * ((u : ℝ) * (Nat.clog 2 k + 1)) ^ 2 ∧
        Q'.HasTransversalStructure ∧
        Submodule.span ℂ {O' | ∃ ζ, O' = Q'.postRun ζ} =
          Submodule.span ℂ {O' | ∃ ζ, O' = Qbar.postRun ζ} ∧
        Q'.postRun (fun _ => 1) = Qbar.postRun (fun _ => 1) := by sorry

end AdvFTQC.LargeAlphabet
