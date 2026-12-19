-- Prove2me | Theorems.hex_8e.hex_af.Thm_QuantumXY_Sampling_prefix_table
-- name    : QuantumXY.Sampling.prefix_table
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T19:39:22.45625+00:00
-- url     : https://prove2.me/theorems/8eafc5f7-d889-5687-ab4d-59e4aa5f8d4a
-- title:
--   Sampling with fair bits from approximate cumulative masses
-- statement:
--   Let $\alpha$ be a finite nonempty measurable space of size $m$ with measurable singletons. Fix a measure $\mu$, an enumeration $e_0,\ldots,e_{m-1}$ without repetition and a positive integer $K$. Write $p_a$ for the real-valued singleton mass $\mu.\mathrm{real}(\{a\})$, and put $N=2^{1+\lfloor\log_2(4Km)\rfloor}$. Suppose $s_{i+1}-s_i=p_{e_i}$ for $0\le i<m$. Let $f_0,\ldots,f_m$ be nonnegative rationals with $f_0=0$, $f_m=1$ and $|f_j-s_j|\le1/(2N)$ for $0\le j\le m$.
--
--   Set $B_j=4j+\lfloor(N-4m)f_j\rfloor$. There is a map $c$ from the $N$ words numbered $0,\ldots,N-1$ to $\alpha$ such that
--   $$
--   c(w)=e_i\quad\Longleftrightarrow\quad B_i\le w<B_{i+1}.
--   $$
--   For **every** family of natural numbers $u_a$ with $Np_a\le u_a\le Np_a+2$ and a uniform word $U$,
--   $$
--   \Pr[c(U)=a]\ \ge\ \frac{\lceil(1-1/K)u_a\rceil}{N}
--   \quad\text{for all }a\in\alpha .
--   $$
--   No monotonicity of the rational estimates is assumed. The construction is used in the fair-bit sampling step of [Galatan, v2, §8](https://doi.org/10.5281/zenodo.25395811).
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/PrefixTable.lean#L50-L123

import Definitions.hex_cb.hex_b2.Def_QuantumXYSampling
open MeasureTheory QuantumXY.Sampling

theorem QuantumXY.Sampling.prefix_table {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) {K : ℕ} (hK : 0 < K)
    (e : Fin (Fintype.card α) ≃ α) (s : ℕ → ℝ) (f : ℕ → ℚ)
    (hs : ∀ i : Fin (Fintype.card α), s (i.val+1) - s i.val = μ.real {e i})
    (h0 : f 0 = 0) (hm : f (Fintype.card α) = 1)
    (hn : ∀ j ≤ Fintype.card α, 0 ≤ f j)
    (hf : ∀ j ≤ Fintype.card α, |(f j : ℝ) - s j| ≤ 1/(2*2^bits α K : ℝ)) :
    let B := prefixBoundary (2^bits α K) (Fintype.card α) f
    ∃ c : Word (bits α K) → α,
      (∀ w i, c w = e i ↔ B i.val ≤ w.val ∧ w.val < B (i.val+1)) ∧
      ∀ u, Covers μ K u → ∀ a,
        (request K u a : ℝ) / 2^bits α K ≤ ((fair (bits α K)).map c).real {a} := by sorry
