-- Prove2me | Theorems.hex_93.hex_81.Thm_QSimSec_lemma_2_combination
-- name    : QSimSec.lemma_2_combination
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:21.775183+00:00
-- url     : https://prove2.me/theorems/9381c2b3-d78c-5af5-8b35-056603e36854
-- title:
--   Lemma 2 (Combination) (corrected: combination built from the canonisation with $\tilde l=0$ on final states) — combining two machines leaves every view unchanged
-- statement:
--   Let $\hat C$ be a closed collection and $M_1\ne M_2$ machines of $\hat C$, each a master scheduler or a simple machine (a combination of such machines is again one of these). Assume that no machine of $[\hat C]$ other than $M_1,M_2$ has the name $\mathrm{name}_{M_1}\mathrm{name}_{M_2}$ of $\mathrm{Comb}(M_1,M_2)$, the combination built from the corrected canonisations. Let $\hat D:=\hat C\setminus\{M_1,M_2\}\cup\{\mathrm{Comb}(M_1,M_2)\}$. Then
--   1. $\hat D$ is closed;
--   2. for every simple machine or master scheduler $M\in\hat C\setminus\{M_1,M_2\}$ and every $k\in\mathbb N$: $\mathrm{view}_{\hat C,k}(M)=\mathrm{view}_{\hat D,k}(M)$;
--   3. for every $k$, the view of $M_1$ extracted from $\mathrm{view}_{\hat D,k}(\mathrm{Comb}(M_1,M_2))$ (replace each record $(\mathrm{name},(s_1,s_2),(I_1,I_2),(s_1',s_2'),(O_1,O_2),P)$ with $P\cap\mathrm{Ports}_{M_1}\ne\emptyset$ by $(\mathrm{name}_{M_1},s_1,I_1,s_1',O_1,P)$ and delete the others) is $\mathrm{view}_{\hat C,k}(M_1)$;
--   4. the same holds for $M_2$;
--   5. for the combination $\mathrm{Comb}'(M_1,M_2)$ built as printed (from the canonisation of Definition 14), $\hat D':=\hat C\setminus\{M_1,M_2\}\cup\{\mathrm{Comb}'(M_1,M_2)\}$ is closed and $\mathrm{view}_{\hat C,k}(M)=\mathrm{view}_{\hat D',k}(M)$ for every simple machine or master scheduler $M\in\hat C\setminus\{M_1,M_2\}$ and every $k$.
--
--   Differences from the source:
--   - correction: Comb(M1, M2) built from the canonisation of Definition 14, which keeps l_M → the extracted-view clauses are stated for comb M₁ M₂ = combWith canonCorr, whose canonisations have length function l̃(c, p) = 0 for c ∈ Fin (closedness and the other machines' views are stated for comb and for the printed combPrinted); reason: the proof (Appendix A.1, p. 43) uses 'l(s, p) = 0 for all in-ports of M̃1 (since M̃1 was canonised)' and 'l_MCS(s, clk⊳?) = 0 (because M̃1 was normalised)'; counterexample to the printed version: Ĉ = {X, M2}, X with ports clk⊳? only, 1^k ∈ Fin_X, l_X ≡ ∞, M2 simple with ports a!, a?, a⊳! and Fin = ∅; run_{Ĉ,k} is empty (X is final at once), but in D̂ the combination is never final (Fin_C = Fin_X × ∅), keeps clk⊳? (l = ∞) and appends a record with P = {clk⊳?} in every round, so the view extracted for X is infinite (DISPROOF.md)
--   - correction: Definition 15: Δ_C := Δ_{M1} ⊗ Δ_{M̃2} → Δ_C = Δ̃₁ ⊗ Δ̃₂; reason: typo: Steps 8′ and 8″ of Appendix A.1 (p. 43) apply Δ_{M̃1} and Δ_{M̃2}, and the definition is stated in terms of the canonisations
--   - correction: extraction '(name_M1, s1, I1, s′1, O′1, P)' from 'v := view_D̂(M1)' → extract₁ maps a record of Comb(M₁, M₂) to (name_M1, s1, I1, s1′, O1, P) and is applied to view_{D̂,k}(Comb(M₁, M₂)); reason: typo: M1 is not in D̂; the record (O1, O2) has no O′1; the appendix's map f (p. 44) uses O1
--   - reading: view_Ĉ(M) = view_D̂(M) 'for all k ∈ ℕ' → viewDist C k M = viewDist D k M for every k : ℕ+, for M ∈ Ĉ \ {M1, M2} a simple machine or master scheduler; reason: Definition 12 defines views on security parameter k for simple machines and master schedulers
--   - reading: M1, M2 ∈ Ĉ → M₁ ≠ M₂; reason: Definition 15 requires M1, M2 to have disjoint port sets, and the lemma removes both from Ĉ
--   - encoding: D̂ := Ĉ \ {M1, M2} ∪ {Comb(M1, M2)} is a collection → hypothesis: no machine of [Ĉ] other than M1, M2 has the name name_M1 name_M2; reason: nondegeneracy: otherwise D̂ has two machines with one name, is not a collection (Definition 4) and has no run
--   - reading: Lemma 2 states view equalities for D̂ → additional conclusion IsClosed D̂; reason: view_D̂ is defined only for a closed collection; Lemma 1 states the analogous closedness explicitly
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
--   D. Unruh, Simulatable Security for Quantum Protocols, arXiv:quant-ph/0409125v2, Lemma 2 (Combination)

import Mathlib
import Definitions.hex_c4.hex_be.Def_QSimSec_Network
import Definitions.hex_32.hex_a3.Def_QSimSec_Combination

open scoped ENNReal NNReal

noncomputable section

namespace QSimSec

/-- arXiv:quant-ph/0409125v2, Lemma 2 (Combination) (pp. 37-38; proof in Appendix A.1), with the
combination built from the corrected canonisation. Let `Ĉ` be a closed collection and `M₁ ≠ M₂`
machines of `Ĉ`, each a master scheduler or a simple machine (a combination is one of these), such
that the name `name₁ name₂` of `Comb(M₁, M₂)` is not the name of another machine of `[Ĉ]`, and let
`D̂ := Ĉ \ {M₁, M₂} ∪ {Comb(M₁, M₂)}`. Then `D̂` is closed; for every simple machine or master
scheduler `M ∈ Ĉ \ {M₁, M₂}` and every `k ∈ ℕ`, `view_{Ĉ,k}(M) = view_{D̂,k}(M)`; and the views of
`M₁` and `M₂` extracted from `view_{D̂,k}(Comb(M₁, M₂))` are `view_{Ĉ,k}(M₁)` and `view_{Ĉ,k}(M₂)`.
For the combination built from the printed canonisation (`combPrinted`), the first two clauses
(closedness and the unchanged views of the other machines) are stated as well; only the extracted
views fail for it (DISPROOF.md). -/
theorem lemma_2_combination (σ : Setup) (C : Set (Machine σ)) (hC : IsClosed C)
    (M₁ M₂ : Machine σ) (h₁ : M₁ ∈ C) (h₂ : M₂ ∈ C) (hne : M₁ ≠ M₂)
    (hk₁ : IsSimple M₁ ∨ IsMaster M₁) (hk₂ : IsSimple M₂ ∨ IsMaster M₂)
    (hname : ∀ M ∈ completion C, M ≠ M₁ → M ≠ M₂ → M.name ≠ M₁.name ++ M₂.name) :
    IsClosed (insert (comb M₁ M₂) (C \ {M₁, M₂})) ∧
    (∀ M ∈ C \ {M₁, M₂}, IsSimple M ∨ IsMaster M → ∀ k : ℕ+,
      viewDist C k M = viewDist (insert (comb M₁ M₂) (C \ {M₁, M₂})) k M) ∧
    (∀ k : ℕ+, viewDist C k M₁ =
      SeqDist.map (extract₁ M₁) (viewDist (insert (comb M₁ M₂) (C \ {M₁, M₂})) k (comb M₁ M₂))) ∧
    (∀ k : ℕ+, viewDist C k M₂ =
      SeqDist.map (extract₂ M₂) (viewDist (insert (comb M₁ M₂) (C \ {M₁, M₂})) k (comb M₁ M₂))) ∧
    IsClosed (insert (combPrinted M₁ M₂) (C \ {M₁, M₂})) ∧
    (∀ M ∈ C \ {M₁, M₂}, IsSimple M ∨ IsMaster M → ∀ k : ℕ+,
      viewDist C k M = viewDist (insert (combPrinted M₁ M₂) (C \ {M₁, M₂})) k M) := by sorry

end QSimSec
