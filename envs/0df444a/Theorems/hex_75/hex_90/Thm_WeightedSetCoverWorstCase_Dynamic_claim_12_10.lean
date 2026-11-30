-- Prove2me | Theorems.hex_75.hex_90.Thm_WeightedSetCoverWorstCase_Dynamic_claim_12_10
-- name    : WeightedSetCoverWorstCase.Dynamic.claim_12_10
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-09T20:30:26.497394+00:00
-- url     : https://prove2.me/theorems/75903dc3-0b49-453f-86d3-da1db4251473
-- title:
--   Claim 12.10 — every defined critical snapshot has $|X^\star(q)|\ge10/\varepsilon$ and $|\mathrm{ADV}[\tau^\star(q),t]|\le(2\varepsilon/9)|X^\star(q)|$
-- statement:
--   Let $0<\varepsilon<1/10$, $(c,ev)$ a run on a legal sequence, and $t$ a time unit (ending at event $N_t$), with the critical threads, $p_{\mathrm{uni}}$, $\tau^\star(q)$ and $X^\star(q)$ of §12.1. For each $q\in[0,L]$ for which $\tau^\star(q)$ is defined, $|X^\star(q)|\ge10/\varepsilon$ and the number of adversarial updates after $\tau^\star(q)$ and no later than $t$ is at most $(2\varepsilon/9)|X^\star(q)|$.
--
--   Differences from the source:
--   - encoding: the algorithm of §7 (Algorithms 1–9), which leaves free the scan order of preprocessing, the order of freezing inside a greedy copy, ties in the greedy selection and ties among cheapest sets → every run (c, ev) of the transition relation Step ε (IsRun), every free choice ranging over all allowed values; c i is the state before event i; reason: the paper's claims are made for every resolution of these choices; quantifying over all runs states them for all
--   - reading: an arbitrary initial live set U₀ (§6.1), for which no initialization procedure is given → runs start from the empty state on an update sequence legal from ∅; an initial U₀ is a prefix of insertions; reason: every history (U₀, updates) is the suffix of a legal sequence from ∅ that first inserts U₀; the paper fixes no other initialization
--   - encoding: costs normalized into [1/C, 1] by a common factor, C an integer (§6.1) → levels use ncost s = c(s)/max c, C = ⌈max c / min c⌉, L = max{1, ⌈log_{1+ε}(C n)⌉}, σ = 1000L²/ε, and Algorithm 9's count is ⌈σ⌉; reason: §6.1's normalization made explicit (max c ↦ 1); count > 0 holds exactly ⌈σ⌉ times
--   - encoding: element versions (§6.1), time units and snapshots (§8 notation) → versions are natural numbers in insertion order; crit true counts a time unit, and EndUnit observes its post-state after the following termination check (Algorithm 9, lines 11–13); reason: §12.1 takes completed-unit snapshots before the next activation; the tail case of Claim 12.10 (PDF 62) requires the exhausted thread to have terminated at this boundary
--   - reading: an element inserted while T_k is in preprocessing (footnote 9: scanning it or not does not matter) → it is also queued for scanning, as in the implementation of §13; reason: the paper allows both; §13 scans it, and the time-unit counts follow §13
--   - encoding: on a deletion, the unique running thread owning a coverage that contains e (Algorithm 6, line 6) → the lowest such thread and its first such copy; reason: uniqueness is Lemma 8.8; on reachable states the choice is the paper's
--   - reading: 0 < ε < 1/10 is a sufficiently small constant (§6.1) → every ε with 0 < ε < 1/10; reason: the stronger of the two readings
--   - encoding: the snapshots τ⋆(q) of §12.1 (just after a greedy selection, or just after an activation) → the event τ = tauStar q and the state just after it; ADV counts update events τ+1..N_t; reason: the greedy selection is its own event, so the snapshot is a state of the run
--   - generalization: a finite family S of subsets of the base universe → a finite indexed family of subsets, possibly with repeated underlying subsets; reason: an injective enumeration gives every source instance; positive-cost duplicates do not invalidate the counting, covering, or operational bounds
--   - generalization: the standing polynomial cost-ratio bound of §6.1 → no aspect bound in these structural and lifetime claims; reason: these claims retain L and sigma rather than replacing them by log n; their proofs do not require a polynomial bound on C
-- source:
--   Bhattacharya, Cen, Farokhnejad and Panigrahi (2026), Fully Dynamic Weighted Set Cover: Worst-Case Recourse and Update Time, STOC 2027 submission, supplied PDF sha256 28a86be41fbea2451c118c89c7385500105ced4b59ab5e66110721ebf0909337, Claim 12.10, p. 56 (PDF 59)

import Mathlib
import Definitions.hex_ed.hex_66.Def_DynSetCover_Instance
import Definitions.hex_35.hex_60.Def_WeightedSetCoverWorstCase_Dynamic_Problem
import Definitions.hex_5b.hex_bd.Def_WeightedSetCoverWorstCase_Dynamic_Algorithm
import Definitions.hex_7e.hex_3d.Def_WeightedSetCoverWorstCase_Dynamic_Analysis

namespace WeightedSetCoverWorstCase.Dynamic

theorem claim_12_10 (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 10) (inst : Instance)
    (ups : List (Update inst.u)) (hups : LegalSeq ∅ ups) (c : ℕ → AlgState inst) (ev : ℕ → Ev)
    (hrun : IsRun inst ε ups c ev)
    (Nt : ℕ) (hNt : EndUnit c ev Nt) :
    ∀ q ≤ Lpar inst ε, ∀ τ : ℕ, tauStar c ev Nt q = some τ →
      10 / ε ≤ ((xStar c ev Nt q).card : ℝ) ∧
        (advCount ev τ Nt : ℝ) ≤ 2 * ε / 9 * ((xStar c ev Nt q).card : ℝ) := by sorry

end WeightedSetCoverWorstCase.Dynamic
