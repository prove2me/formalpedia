-- Prove2me | Theorems.hex_b1.hex_99.Thm_QSimSec_theorem_1_simple_composition
-- name    : QSimSec.theorem_1_simple_composition
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:38.517218+00:00
-- url     : https://prove2.me/theorems/b1990548-c86a-5187-862f-b7f2b7d96ffa
-- title:
--   Theorem 1 (Simple composition) (corrected: composability hypothesis of $(\hat M_0',S_0)$ with $(\hat M_1,S_1)$) — composing with a common structure preserves the four security relations
-- statement:
--   Let $(\hat M_0,S_0)$, $(\hat M_0',S_0)$ and $(\hat M_1,S_1)$ be structures such that $(\hat M_0,S_0),(\hat M_1,S_1)$ are composable and $(\hat M_0',S_0),(\hat M_1,S_1)$ are composable, and assume $\mathrm{ports}(\hat M_0')\cap S_1^c=\mathrm{ports}(\hat M_0)\cap S_1^c$. Let $\mathrm{SMALL}$ be a class of small functions. Then the compositions $(\hat M_0,S_0)\|(\hat M_1,S_1)=(\hat M_0\cup\hat M_1,S)$ and $(\hat M_0',S_0)\|(\hat M_1,S_1)=(\hat M_0'\cup\hat M_1,S')$ have the same service ports $S=S'$, and
--   $$(\hat M_0,S_0)\ge(\hat M_0',S_0)\implies(\hat M_0,S_0)\|(\hat M_1,S_1)\ge(\hat M_0',S_0)\|(\hat M_1,S_1)$$
--   for each of perfect, strict statistical (for $\mathrm{SMALL}$), universal perfect and universal strict statistical (for $\mathrm{SMALL}$) security.
--
--   Differences from the source:
--   - correction: hypothesis '(M̂′0, S0) and (M̂′0, S0) are composable' → Composable M₀' S₀ M₁ S₁; reason: typo: the conclusion composes (M̂′0, S0) with (M̂1, S1), and the parallel hypothesis for M̂0 reads '(M̂0, S0), (M̂1, S1) are composable'
--   - reading: conclusion (M̂0, S0)∥(M̂1, S1) ≥ (M̂′0, S0)∥(M̂1, S1) → composeServ M₀ S₀ M₁ S₁ = composeServ M₀' S₀ M₁ S₁, and the relation between (M̂0 ∪ M̂1, S) and (M̂′0 ∪ M̂1, S) for this common S; reason: Definition 13 compares structures with identical service ports; the equality follows from the hypotheses (an S1-port p is free in the composition iff pᶜ is not a port of M̂0, resp. M̂′0, and ports(M̂′0) ∩ S1ᶜ = ports(M̂0) ∩ S1ᶜ), so it is stated as part of the conclusion rather than left implicit
--   - reading: 'Here ≥ may denote perfect, strict statistical, universal perfect and universal strict statistical security' → four conjuncts, the statistical ones for every class SMALL of small functions; reason: the theorem is claimed for each of the four relations
--   - reading: Definition 16 for n structures, second condition S1 ∩ free([M̂2]) = S2 ∩ free([M̂1]) → Composable for two structures, with the condition as printed; the composition's service ports composeServ = (S1 ∪ S2) ∩ free([M̂1 ∪ M̂2]) (printed '( M̂, s)'); reason: Theorem 1 composes two structures; the printed second condition names only indices 1 and 2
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
--   - correction: Definition 9: 'Ports_H ∪ forb(M̂, S) = ∅' and 'Conf^{M̂2}(M̂, S)' → ∀ p ∈ Ports_H, p ∉ forb(M̂, S) (∩), and IsSuitableConf M₁ M₂ S H A for Conf^{M̂2}(M̂1, S); reason: typo: the text says 'H is a machine … without forbidden ports'; the suitable configurations are defined as a subset of Conf(M̂1, S)
--   - correction: Definition 13: '(M̂1, S) is perfectly [strictly statistically] as secure as (M̂1, S)' → SecPerf M₁ M₂ S (resp. SecStat …): (M̂1, S) as secure as (M̂2, S); reason: typo: the relation is (M̂1, S) ≥ (M̂2, S)
--   - reading: Definition 11: 'the distributions are discrete and their statistical distances … are small', StatDist = ½ Σ_{d ∈ D_k} |Pr(var_k = d) − Pr(var'_k = d)| → IsDiscrete (point masses of finite and infinite sequences sum to 1) for every k, and k ↦ statDist (the sum over all finite and all infinite sequences, in [0, ∞], then toNNReal) ∈ SMALL; reason: 'discrete' is read as countable support; under it the statistical distance is at most 1, so toNNReal changes no value
--   - encoding: security parameters k ∈ ℕ = {1, 2, …}; SMALL a set of functions ℕ → ℝ≥0 → k : ℕ+; SMALL : Set (ℕ+ → ℝ≥0); reason: the paper's ℕ excludes 0 (Section 1.15)
-- source:
--   D. Unruh, Simulatable Security for Quantum Protocols, arXiv:quant-ph/0409125v2, Theorem 1 (Simple composition)

import Mathlib
import Definitions.hex_6a.hex_f3.Def_QSimSec_Distributions
import Definitions.hex_f8.hex_7e.Def_QSimSec_Security

open scoped ENNReal NNReal

noncomputable section

namespace QSimSec

/-- arXiv:quant-ph/0409125v2, Theorem 1 (Simple composition) (p. 39). Let `(M̂₀, S₀)`, `(M̂₀', S₀)`
and `(M̂₁, S₁)` be structures such that `(M̂₀, S₀), (M̂₁, S₁)` are composable and `(M̂₀', S₀),
(M̂₁, S₁)` are composable, and `ports(M̂₀') ∩ S₁ᶜ = ports(M̂₀) ∩ S₁ᶜ`. Then the compositions
`(M̂₀ ∪ M̂₁, S)` and `(M̂₀' ∪ M̂₁, S')` have the same service ports `S = S'`, and
`(M̂₀, S₀) ≥ (M̂₀', S₀)` implies `(M̂₀, S₀) ∥ (M̂₁, S₁) ≥ (M̂₀', S₀) ∥ (M̂₁, S₁)`, for perfect, strict
statistical (every class `SMALL` of small functions), universal perfect and universal strict
statistical security. -/
theorem theorem_1_simple_composition (σ : Setup) (SMALL : Set (ℕ+ → ℝ≥0))
    (hSMALL : IsSmallClass SMALL) (M₀ M₀' M₁ : Set (Machine σ)) (S₀ S₁ : Set (Port σ))
    (h₀ : IsStructure M₀ S₀) (h₀' : IsStructure M₀' S₀) (h₁ : IsStructure M₁ S₁)
    (hc : Composable M₀ S₀ M₁ S₁) (hc' : Composable M₀' S₀ M₁ S₁)
    (hports : portsOf M₀' ∩ Port.comp '' S₁ = portsOf M₀ ∩ Port.comp '' S₁) :
    composeServ M₀ S₀ M₁ S₁ = composeServ M₀' S₀ M₁ S₁ ∧
    (SecPerf M₀ M₀' S₀ → SecPerf (M₀ ∪ M₁) (M₀' ∪ M₁) (composeServ M₀ S₀ M₁ S₁)) ∧
    (SecStat SMALL M₀ M₀' S₀ →
      SecStat SMALL (M₀ ∪ M₁) (M₀' ∪ M₁) (composeServ M₀ S₀ M₁ S₁)) ∧
    (SecPerfUniv M₀ M₀' S₀ → SecPerfUniv (M₀ ∪ M₁) (M₀' ∪ M₁) (composeServ M₀ S₀ M₁ S₁)) ∧
    (SecStatUniv SMALL M₀ M₀' S₀ →
      SecStatUniv SMALL (M₀ ∪ M₁) (M₀' ∪ M₁) (composeServ M₀ S₀ M₁ S₁)) := by sorry

end QSimSec
