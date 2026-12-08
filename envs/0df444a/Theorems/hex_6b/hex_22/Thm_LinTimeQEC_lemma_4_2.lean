-- Prove2me | Theorems.hex_6b.hex_22.Thm_LinTimeQEC_lemma_4_2
-- name    : LinTimeQEC.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:14.454629+00:00
-- url     : https://prove2.me/theorems/6b22d042-20f8-51f0-b401-0104f58203d2
-- title:
--   Lemma 4.2 (p. 18): log-depth linear-size encoding and log-depth O(n_k log n_k) decoding of Q_k
-- statement:
--   In the setting of Section 4.3, suppose the $R^{(j)}_k$ ($j=1,2$, $k\ge1$) have encoders of constant depth and linear gate count, and constant-depth linear-size Boolean-circuit error-reduction algorithms which, after Pauli errors on $v$ message and $t$ check qubits with $v,t\le\delta^{(j)}N$, leave a message error of weight $\le\max(\varepsilon^{(j)}v,\varepsilon^{(j)}t)$; let $Q_0$ have a decoding procedure (Boolean classical steps) correcting every Pauli error on at most $\delta_0N_0$ qubits. If $\varepsilon^{(1)},\varepsilon^{(2)}\le(1-r^{(1)})/r^{(1)}$ (37), there is $C$ such that for every $k$: $Q_k$'s encoder (hence unencoder) has depth $\le C(1+\log n_k)$ and $\le Cn_k$ gates, and $Q_k$ has a decoding procedure correcting every Pauli error on at most $\Delta N(Q_k)$ qubits (38) with $\le Cn_k$ quantum gates, quantum depth $\le C(1+\log n_k)$, classical depth $\le C(1+\log n_k)$ and $\le Cn_k(1+\log n_k)$ classical gates.
--
--   Differences from the source:
--   - reading: Pauli errors on the channel, faultless unencoding and decoding (code-capacity setting, pp. 2, 12, 14; Remark 4.2) → Pauli-frame semantics; a decoding procedure is a hybrid protocol (the encoder reversed, interleaved with X/Z measurements of check qubits, classical computation and Pauli corrections) and "corrects" means zero residual Pauli error on the message qubits after every Pauli error of weight ≤ the bound; reason: error discretisation (p. 12) reduces correction to Pauli errors; the paper’s decoders alternate quantum unencoding and classical error reduction (Remark 4.2)
--   - reading: constant depth, linear-time, logarithmic depth, O(n_k log n_k) → depth ≤ c, size ≤ c·N for the R⁽ʲ⁾_k (Boolean circuits of fan-in 2 for the classical algorithms); conclusions ≤ C(1 + log n_k), ≤ C n_k, ≤ C n_k (1 + log n_k) with one C for all k; natural log; reason: uniform constants over the family (p. 18-20); the log base only changes C
--   - reading: Q_0 "corrected by brute force in constant time" → Q_0 has a hybrid decoding procedure with Boolean-circuit classical steps correcting every Pauli error on at most δ0·N_0 qubits; reason: a fixed code is decoded by a fixed (lookup) circuit
--   - encoding: the family of Section 4.3 → LinTimeQEC.ConcatFamily (integral sizes, concatenation as qubit embeddings); reason: no instance changes
--   - encoding: number of quantum gates; depth → gate counts include single-qubit preparations, measurements and Pauli corrections; depth counts nonempty layers (classical depths of successive classical steps add up); reason: changes linear / logarithmic bounds only by constant factors
-- source:
--   arXiv:2603.04543v2, Lemma 4.2, p. 18

import Mathlib
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code
import Definitions.hex_4c.hex_94.Def_LinTimeQEC_Protocol
import Definitions.hex_38.hex_65.Def_LinTimeQEC_ErrorReduction
import Definitions.hex_e6.hex_a3.Def_LinTimeQEC_Concat

set_option autoImplicit false

namespace LinTimeQEC

/-- **Lemma 4.2** (arXiv:2603.04543v2, p. 18). In the setting of Section 4.3, suppose that the
`R⁽ʲ⁾_k` (`j = 1, 2`) have encoding (hence unencoding) circuits of constant depth and a linear
number of gates, and constant-depth, linear-size (Boolean-circuit) error-reduction algorithms
`alg1 k`, `alg2 k` which, after Pauli errors on `v` message and `t` check qubits with
`v, t ≤ δ⁽ʲ⁾ N`, leave a message error of weight at most `max(ε⁽ʲ⁾ v, ε⁽ʲ⁾ t)`; let `Q₀` be
decodable (by a protocol with Boolean-circuit classical steps) from every Pauli error on at
most `δ₀ N₀` qubits. If `ε⁽¹⁾, ε⁽²⁾ ≤ (1 − r⁽¹⁾)/r⁽¹⁾` (37), then `Q_k` is encoded (and
unencoded) by circuits of depth `O(log n_k)` with `O(n_k)` gates, and has a decoding procedure
of quantum and classical depth `O(log n_k)`, with `O(n_k)` quantum gates and
`O(n_k log n_k)` classical gates, correcting a `Δ`-fraction of Pauli errors (38), uniformly
in `k`. -/
theorem lemma_4_2 (r1 r2 ε1 ε2 δ1 δ2 δ0 : ℝ) (n0 : ℕ) (n : ℕ → ℕ)
    (Q R1 R2 : ℕ → EncodedCode) (alg1 alg2 : ℕ → BoolCircuit)
    (hfam : ConcatFamily r1 r2 n0 n Q R1 R2)
    (hR1 : ∀ k, 1 ≤ k → ReducesErrorsMax BoolModel (R1 k) (alg1 k) ε1 δ1)
    (hR2 : ∀ k, 1 ≤ k → ReducesErrorsMax BoolModel (R2 k) (alg2 k) ε2 δ2)
    (hcost : ∃ c : ℝ, ∀ k, 1 ≤ k →
      ((R1 k).encDepth : ℝ) ≤ c ∧ ((R1 k).encGates : ℝ) ≤ c * (R1 k).N ∧
      ((R2 k).encDepth : ℝ) ≤ c ∧ ((R2 k).encGates : ℝ) ≤ c * (R2 k).N ∧
      ((alg1 k).depth : ℝ) ≤ c ∧ ((alg1 k).size : ℝ) ≤ c * (R1 k).N ∧
      ((alg2 k).depth : ℝ) ≤ c ∧ ((alg2 k).size : ℝ) ≤ c * (R2 k).N)
    (dec0 : Protocol (Q 0).N BoolModel.Prog)
    (hdec0 : CorrectsUpTo BoolModel (Q 0) dec0 (δ0 * (Q 0).N))
    (h37 : ε1 ≤ (1 - r1) / r1 ∧ ε2 ≤ (1 - r1) / r1) :
    ∃ C : ℝ, ∀ k,
      ((Q k).encDepth : ℝ) ≤ C * (1 + Real.log (n k)) ∧ ((Q k).encGates : ℝ) ≤ C * n k ∧
      ∃ dec : Protocol (Q k).N BoolModel.Prog,
        CorrectsUpTo BoolModel (Q k) dec (concatFraction r1 r2 δ1 δ2 δ0 * (Q k).N) ∧
        (dec.qGates : ℝ) ≤ C * n k ∧ (dec.qDepth : ℝ) ≤ C * (1 + Real.log (n k)) ∧
        (Protocol.boolDepth dec : ℝ) ≤ C * (1 + Real.log (n k)) ∧
        (Protocol.boolSize dec : ℝ) ≤ C * n k * (1 + Real.log (n k)) := by sorry

end LinTimeQEC
