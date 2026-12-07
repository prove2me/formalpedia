-- Prove2me | Theorems.hex_a7.hex_72.Thm_LocalDecodersFT_theorem_7_1
-- name    : LocalDecodersFT.theorem_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:47.974505+00:00
-- url     : https://prove2.me/theorems/a772d19a-c6ae-512b-bef9-66bda3b85245
-- title:
--   Theorem 7.1 — stretched-exponential lifetime for the hierarchical streaming decoders
-- statement:
--   There exist constants $p^*,c,c_r,C',\alpha>0$, a positive integer $t_0$, sparsity parameters $(\beta,\gamma,n)$ satisfying (2.2) with $n$ even, and a positive integer $q$ such that the following holds. Consider the coarse-grained repetition-code decoder on a ring of length $L$ and the coarse-grained toric-code decoder on an $L\times L$ torus, with coarse-graining factor $n$, clock period $q$ and timer range $t_0$. Let $L$ and the number of slices $K$ satisfy $n^K\mid L$ and $K\ge k_L$, and let the spacetime faults have any $p$-bounded law with $0<p<p^*/2$. Start from the all-0 state, run $T$ rounds, and perform the destructive readout of Section 6.4 with cleanout constant $c_r$. Then for both decoders and every $T\ge1$
--   $$\mathbb P[\text{logical failure by time }T]\le T\,C'\exp(-cL^\alpha).$$
--
--   These decoders use only a constant density of classical resources.
--
--   Differences from the source:
--   - reading: fixed shortest correction strings with a fixed translation-invariant tie-breaking convention (toric child-to-parent strings) → horizontal along the child's row to the parent's column, then vertical, each the shorter way around, ties toward +x (resp. +y); reason: the paper leaves the convention to be fixed; this is one such convention
--   - reading: defects remaining after cleanout → a defect in some slice, an odd arrival parity, or a promotion record still in flight; reason: records in flight and unprocessed arrival parities are defects not yet delivered
--   - reading: q = 3 in Section 7.2; theorem: an integer q > 0 → one clock period q for both hierarchies, toric messages growing at c ∈ {0,1} and defects moving at c = 0; reason: the theorem asserts one integer q; q = 3 is the instance of Section 7.2
--   - reading: n even and L divisible by n^K (standing assumption of Section 7.1) → n even among the existential constants; n^K ∣ L as a hypothesis; reason: the standing assumption of Section 7.1, p. 77
--   - reading: k_L: the smallest k such that a single-cluster history of initial diameter w_k can expand to support a logical operator or prevent termination → the smallest k such that some single-cluster history of diameter ≤ w_k, run alone with k+1 slices (slice k the back wall) and read out, still holds a defect after cleanout or has an activity region whose spatial projection contains the support of a non-trivial X-logical; reason: the paper's definition is informal (p. 58); this is the reading the proof of Theorem 6.1 uses (single-cluster runs with slice k as back wall)
--   - encoding: p-bounded Pauli noise on data qubits → p-bounded bit-flip (X) faults on data qubits; reason: only the X part of the noise affects Z readout, and the X part of p-bounded Pauli noise is p-bounded
--   - reading: logical failure: defects remain after cleanout, or correction and accumulated error differ by a non-trivial logical operator → defects remain after ⌈c_r L⌉ cleanout steps, or correction + E_T is not an X-type stabilizer; reason: with no defects left the residual has trivial syndrome, so not being a stabilizer means being a non-trivial logical
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 7.1, p. 88

import Mathlib
import Definitions.hex_8b.hex_b3.Def_LocalDecodersFT_Hierarchical

namespace LocalDecodersFT

/-- Theorem 7.1 (stretched-exponential lifetime for hierarchical streaming decoders;
arXiv:2609.11457v2, p. 88). There exist constants `p*, c, c_r, C', α > 0`, a positive integer `t₀`,
sparsity parameters `(β, γ, n)` satisfying (2.2) with `n` even (the standing assumption of
Section 7.1), and a positive integer `q` such that: for both the coarse-grained repetition-code
decoder (ring of length `L`) and the coarse-grained toric-code decoder (`L × L` torus) with
coarse-graining factor `n`, clock period `q` and timer range `t₀`, every `L` and number of slices
`K` with `n^K ∣ L` and `K ≥ k_L`, every `p`-bounded law of the spacetime faults with
`0 < p < p*/2`, cleanout constant `c_r`, all-0 initial state, `T` rounds and the destructive
readout of Section 6.4: `P[logical failure by time T] ≤ T C' exp(−c L^α)` for every `T ≥ 1`. -/
theorem theorem_7_1 :
    ∃ (pstar c cr C' α : ℝ) (t0 : ℕ) (β γ : ℝ) (n q : ℕ),
      0 < pstar ∧ 0 < c ∧ 0 < cr ∧ 0 < C' ∧ 0 < α ∧ 0 < t0 ∧ SparsityParams β γ n ∧ Even n ∧
      0 < q ∧
      ∀ (toric : Bool) (L : ℕ) [NeZero L],
        let D : DFamily := if toric then (torHier L n q t0).toD n else (repHier L n q t0).toD n
        ∀ (p : ℝ), 0 < p → p < pstar / 2 →
          ∀ μ : MeasureTheory.Measure (D.Loc → Bool), IsPBounded μ p →
            ∀ K : ℕ, n ^ K ∣ L → D.cutoff cr L β n ≤ (K : ℕ∞) →
              ∀ T : ℕ, 1 ≤ T →
                μ {ω | D.Fail K cr L T ω} ≤
                  ENNReal.ofReal (T * C' * Real.exp (-c * (L : ℝ) ^ α)) := by sorry

end LocalDecodersFT
