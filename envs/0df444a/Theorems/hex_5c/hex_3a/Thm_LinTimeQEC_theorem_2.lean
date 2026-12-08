-- Prove2me | Theorems.hex_5c.hex_3a.Thm_LinTimeQEC_theorem_2
-- name    : LinTimeQEC.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:07.714708+00:00
-- url     : https://prove2.me/theorems/5c3a18ca-0565-5c82-8b2e-40ba491abd39
-- title:
--   Theorem 2 (p. 2): explicit asymptotically good qubit codes of any rate with linear-size log-depth encoders and linear-time decoders
-- statement:
--   For every $R\in(0,1)$ there are $\delta>0$, $C>0$ and a family of qubit CSS codes $Q_k$, each encoded by its CNOT circuit, with strictly increasing block lengths $N_k$, rates $K_k/N_k\to R$ and distance $\ge\delta N_k$, together with sequential decoding procedures, such that the family is explicit (a Turing machine outputs the check matrices, encoding circuit and decoding procedure of the member of block length $N$ in time polynomial in $N$) and for every $k$: the encoder (and, reversed, the unencoder) has $\le CN_k$ gates and depth $\le C(1+\log N_k)$, and the decoding procedure has $\le CN_k$ quantum gates and classical (unit-cost RAM) cost $\le CN_k$ and returns the message exactly after every Pauli error on at most $\delta N_k$ qubits.
--
--   Differences from the source:
--   - reading: "an explicit construction of an asymptotically good quantum error-correcting code … with any rate in (0, 1)" → for each R ∈ (0,1), a family with strictly increasing block lengths, K_k/N_k → R and distance ≥ δN_k, whose descriptions (check matrices, encoder, decoder) are output by one Turing machine in time polynomial in the block length (LinTimeQEC.ExplicitInSize); reason: "asymptotically good" as on pp. 2-3; "explicit" = polynomial-time constructible, which is what the proof provides (Theorem 4’s poly(q) algorithm plus a constant-size Q_0, Section 7)
--   - reading: Pauli errors on the channel, faultless unencoding and decoding (code-capacity setting, pp. 2, 12, 14; Remark 4.2) → Pauli-frame semantics; a decoding procedure is a hybrid protocol (the encoder reversed, interleaved with X/Z measurements of check qubits, classical computation and Pauli corrections) and "corrects" means zero residual Pauli error on the message qubits after every Pauli error of weight ≤ the bound; reason: error discretisation (p. 12) reduces correction to Pauli errors; the paper’s decoders alternate quantum unencoding and classical error reduction (Remark 4.2)
--   - reading: "decoded using a classical circuit with a linear number of gates" → sequential classical steps on a unit-cost RAM with total cost ≤ C·N_k; reason: the decoder is the sequential flip algorithm of Section 5.2 through Lemma 4.1, a RAM argument ([SS96, Lemma 9]); a sequential loop is not a linear-size Boolean circuit
--   - reading: "logarithmic depth" → ≤ C(1 + log N_k), natural log; reason: constants absorb the base
--   - generalization: encoding and unencoding circuits with a linear number of gates; also parallel ones of logarithmic depth and a linear number of gates → one encoding circuit with both bounds; reason: the single circuit witnesses both clauses
--   - encoding: number of quantum gates; depth → gate counts include single-qubit preparations, measurements and Pauli corrections; depth counts nonempty layers (classical depths of successive classical steps add up); reason: changes linear / logarithmic bounds only by constant factors
-- source:
--   arXiv:2603.04543v2, Theorem 2, p. 2

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code
import Definitions.hex_4c.hex_94.Def_LinTimeQEC_Protocol
import Definitions.hex_63.hex_ae.Def_LinTimeQEC_Explicit

set_option autoImplicit false

namespace LinTimeQEC

open Filter Topology

/-- **Theorem 2** (arXiv:2603.04543v2, p. 2). For every rate `R ∈ (0, 1)` there is an explicit
asymptotically good family of qubit CSS codes `Q_k` (block lengths `N_k → ∞`, rates
`K_k/N_k → R`, distance `≥ δ N_k`) such that each `Q_k` is encoded (and, by the reversed
circuit, unencoded) by a CNOT circuit with `≤ C N_k` gates and depth `≤ C (1 + log N_k)`, and
has a sequential decoding procedure with `≤ C N_k` quantum gates and `≤ C N_k` classical
(unit-cost RAM) cost returning the message exactly after every Pauli error on at most `δ N_k`
qubits. Explicit: one Turing machine outputs the check matrices, the encoding circuit and the
decoding procedure of the member of block length `N` in time polynomial in `N`. -/
theorem theorem_2 (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ → EncodedCode,
      ∃ seqDec : (k : ℕ) → Protocol (Q k).N RAMModel.Prog,
        StrictMono (fun k => (Q k).N) ∧
        Tendsto (fun k => ((Q k).K : ℝ) / (Q k).N) atTop (𝓝 R) ∧
        ExplicitInSize (fun k => (Q k).N)
          (fun k => (Q k).tokens ++ Protocol.tokens RAMProc.tokens (seqDec k)) ∧
        ∀ k,
          (Q k).Encodes ∧
          ((Q k).encGates : ℝ) ≤ C * (Q k).N ∧
          ((Q k).encDepth : ℝ) ≤ C * (1 + Real.log (Q k).N) ∧
          (Q k).DistanceAtLeast (δ * (Q k).N) ∧
          CorrectsUpTo RAMModel (Q k) (seqDec k) (δ * (Q k).N) ∧
          ((seqDec k).qGates : ℝ) ≤ C * (Q k).N ∧
          (Protocol.seqCost (seqDec k) : ℝ) ≤ C * (Q k).N := by sorry

end LinTimeQEC
