-- Prove2me | Theorems.hex_9d.hex_45.Thm_QSimSec_lemma_1_canonisation_run
-- name    : QSimSec.lemma_1_canonisation_run
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:25.23916+00:00
-- url     : https://prove2.me/theorems/9d45bbac-434c-5ed2-a8c3-44fd369ffa10
-- title:
--   Lemma 1 (corrected: notation typos of Definitions 3, 5, 6) — canonisation preserves closedness and the run, for the printed and the corrected canonisation
-- statement:
--   Let $\hat C$ be a closed collection and $M\in\hat C$ a master scheduler or a simple machine. Let $\tilde M$ be the canonisation of $M$ and $\hat D:=\hat C\setminus\{M\}\cup\{\tilde M\}$. Then $\hat D$ is closed and $\mathrm{run}_{\hat C,k}=\mathrm{run}_{\hat D,k}$ for all $k\in\mathbb N$. This holds both for the canonisation of Definition 14 and for the corrected canonisation, whose length function is $0$ at final states.
--
--   Differences from the source:
--   - generalization: Lemma 1 for the canonisation M̃ of Definition 14 → two conjuncts: for canon M (Definition 14 as printed) and for canonCorr M (length function 0 at final states); reason: the second conjunct is needed by Lemma 2; it holds because Step 5 evaluates the length function only after Step 4 has excluded final states; the first conjunct is the printed lemma
--   - reading: an unspecified alphabet Σ with words Σ*, ε, 1^k, natural numbers encoded as nonempty words (p. 27), queues encoded as words with the empty queue as ε (p. 26) → every Setup: a countable type Σ with symbols 1 and ∼, the word clk, injective encodings natEnc (nonempty words for n ≥ 1) and queueEnc (queueEnc [] = ε), and an injective pairing pair/unpair with pair ε ε = ε and pair 1^k 1^k = 1^k; reason: the paper assumes such encodings without fixing them; Σ must be countable for C^{Σ*} to have a countable basis (Section 1.15); the pairing encodes the pair states of Definition 15 inside Σ* as Definition 2 requires, and exists whenever Σ has a symbol other than 1
--   - encoding: density operators on C^X, superoperators E: P(H) → P(H) (convex-linear, completely positive, 0 ≤ tr E(ρ) ≤ tr ρ), extended by E ⊗ 1 (Section 1.15) → kernels X → X → ℂ in the computational basis; IsPosTC = Hermitian, positive semidefinite on finite sets, summable diagonal; a superoperator on ℂ^S is a map linear on trace-class kernels supported in S × S, completely positive (E ⊗ 1_{ℂ^n} positive for every n, block-wise extension) and trace non-increasing; reason: a positive semidefinite kernel with summable diagonal is exactly a positive trace-class operator on ℓ²(X); a convex-linear map on density operators extends uniquely to a linear map on trace-class operators, and E ⊗ 1 acts block-wise; same machines and same runs
--   - encoding: H_Ĉ = ⊗_{M ∈ [Ĉ]} H_M, H_M = C^{QStates} ⊗ C^{CStates} ⊗ C^I ⊗ C^O → basis labels GState = (name → quantum label) × (name → classical label) × (port → content); coordinates of names and ports outside [Ĉ] stay at ε resp. 1^k and are never touched; reason: machine names and port sets of a collection are pairwise distinct, so the labels of [Ĉ] embed injectively; the untouched coordinates form a fixed pure tensor factor that changes no probability
--   - encoding: run_{Ĉ,k}: the probability distribution of the (finite or infinite) trace produced by the measurement process of Definition 6 → runDist C k t = Pr[the trace begins with t], computed as the sum over all finite paths of rounds whose records are exactly t, ending with the round that appended the last record, of the trace of the unnormalized post-measurement state; views and extractions are image distributions under filterMap (SeqDist.map); reason: a distribution on finite-or-infinite sequences over a fixed alphabet is determined by its prefix probabilities and every consistent prefix family comes from one; equality of distributions is equality of these functions
--   - encoding: records (name, s, I, s', O, P) with I = (I_p)_{p ∈ in(CPorts)}, O = (O_p)_{p ∈ out(CPorts)} → I, O : Port → Σ* with value ε at every port outside in(CPorts) resp. out(CPorts) of the machine; P : Set Port; reason: the index set is determined by the machine named in the record, so the encoding is injective
--   - reading: Definition 2: 'It must be 0 ∈ QStates' → ε ∈ QStates; reason: the run initialises every machine's quantum state to |ε⟩ (Definition 6, Step 1, p. 29; p. 30 'the empty word |ε⟩ as the quantum state'), which needs ε ∈ QStates; buffers have QStates = Queue with the empty queue encoded as ε
--   - reading: Definition 2: 'Ports is the sequence of the ports of the machine' → Ports is a List with no repeated port (Nodup), port names nonempty (Definition 1: names in Σ+); reason: I = (Σ*)^{in(Ports)} has one factor per port and Definition 4 treats the ports of a machine as a set; a repeated port would give two spaces for one port
--   - correction: Definition 3: buffer p̃ := (n∼, (p↔?, p↔!, p⊳?), {p⊳!}, …) and the removal step |(n; m1…mn)⟩ ↦ |(n; m1…m_{i−1}, m_{i+1}…mn)⟩ → CPorts = {p⊳?}; buffer name p∼; after removal the queue has n − 1 entries (a list of words encoded by queueEnc); reason: typo: the buffer has no port p⊳! (its ports are p↔?, p↔!, p⊳?), and the clock in-port must be classical (Definition 2: all clock ports are classical); removing m_i leaves n − 1 messages
--   - correction: Definition 5: [Ĉ] := {ñ | ∃ l, d : (n, l, d) ∈ ports(Ĉ) \ {clk⊳?}} → completion C = C ∪ {buffer p.name | p ∈ ports C, p ≠ clk⊳?}; reason: typo: the text below the definition says 'the completion of Ĉ results from adding to Ĉ all missing buffers', and Definition 6 lets the machines of Ĉ run as elements of [Ĉ]; without Ĉ the condition free([Ĉ]) = {clk⊳?} would fail for every collection with a master scheduler
--   - reading: Definition 5: Ĉ is closed iff free([Ĉ]) = {clk⊳?} → IsClosed C := IsCollection C ∧ IsCollection (completion C) ∧ free (completion C) = {clk⊳?} ∧ C contains a master scheduler; reason: Definition 9 requires '[M̂ ∪ {H, A}] is a closed collection' and Definition 6 runs every machine of [Ĉ] starting from 'the master scheduler X of Ĉ'; this excludes only completions with a clashing buffer name or port, for which H_{[Ĉ]} is not defined, and the degenerate collections in which clk⊳? belongs to a buffer named clk and no master scheduler exists, for which Definition 6 is not defined
--   - correction: Definition 6: H_Ĉ := ⊗_{M ∈ Ĉ} …, and Steps 13-14 'I_{s⊳!}' → the global space covers every machine of [Ĉ] (buffers included); Step 13 selects by O and Step 14 prepares |O_{s⊳!}⟩; reason: typo: Step 11 and Step 14 switch buffers, which live in [Ĉ]; s⊳! is a clock out-port, whose content is the measured output O_{s⊳!} of Step 9 (p. 31: 'still accessible via the variables O_{p⊳!}')
-- source:
--   D. Unruh, Simulatable Security for Quantum Protocols, arXiv:quant-ph/0409125v2, Lemma 1

import Mathlib
import Definitions.hex_c4.hex_be.Def_QSimSec_Network
import Definitions.hex_32.hex_a3.Def_QSimSec_Combination

open scoped ENNReal NNReal

noncomputable section

namespace QSimSec

/-- arXiv:quant-ph/0409125v2, Lemma 1 (p. 37). Let `Ĉ` be a closed collection and `M ∈ Ĉ` a master
scheduler or a simple machine, and let `D̂ := Ĉ \ {M} ∪ {M̃}`. Then `D̂` is closed and
`run_{Ĉ,k} = run_{D̂,k}` for all `k ∈ ℕ`. Stated for the printed canonisation `canon` (Definition 14)
and for the corrected canonisation `canonCorr` (length function `0` at final states). -/
theorem lemma_1_canonisation_run (σ : Setup) (C : Set (Machine σ)) (hC : IsClosed C)
    (M : Machine σ) (hM : M ∈ C) (hkind : IsSimple M ∨ IsMaster M) :
    (IsClosed (insert (canon M) (C \ {M})) ∧
      ∀ k : ℕ+, runDist C k = runDist (insert (canon M) (C \ {M})) k) ∧
    (IsClosed (insert (canonCorr M) (C \ {M})) ∧
      ∀ k : ℕ+, runDist C k = runDist (insert (canonCorr M) (C \ {M})) k) := by sorry

end QSimSec
