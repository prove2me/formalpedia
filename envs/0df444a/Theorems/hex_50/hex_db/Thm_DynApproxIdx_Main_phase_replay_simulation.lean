-- Prove2me | Theorems.hex_50.hex_db.Thm_DynApproxIdx_Main_phase_replay_simulation
-- name    : DynApproxIdx.Main.phase_replay_simulation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:06:33.567596+00:00
-- url     : https://prove2.me/theorems/50dbba6a-beec-5748-8c89-2d064755aa78
-- title:
--   Word-RAM simulation of live and background fixed-scale text indexes
-- statement:
--   Fix the exponential base $c_0>1$ and logarithmic exponent $e_0$ of a restricted text index. There are output complexity parameters $c>1$ and $e$ such that a restricted program $R$ with any failure exponent $b>0$, time constant $K$, and width constant $d$ can be served by one unrestricted word-RAM program. For each fixed valid workload and sufficiently large word width, every external operation $j$, including initialization, has a live replay $X$ and a background replay $Y$ with histories fixed before the input tape is drawn.
--
--   Each replay supplies phase boundaries, the valid update or query history induced by snapshot loading and replay, and a simulated tape with the uniform product law at its own width. On every tape, a completed query forwards the same output as the corresponding query in the live replay, on the same text and pattern. Write $G_X$ and $G_Y$ for the events that the two restricted histories meet their lifetime budgets. The required resource simulation is
--   $$G_X\cap G_Y\ \Longrightarrow\ \text{operation }j\text{ meets its unrestricted time and space bounds},\quad\text{almost surely}.$$
--
--   This is the machine implementation needed by the phase argument of Lemma 3.4. The construction in Appendix A initializes by inserting and deleting padding, loads a snapshot in the background, and interleaves replay of arriving edits until the switch. Earlier nontermination can be excluded for the resource implication; completed answers are required to agree on every tape. The marginal tape laws suffice even when the two replays are dependent.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Lemma 3.4, §3.2, pp. 14–16, and Appendix A, pp. 56–57 (PDF 58–59), Rebuilding, Scheduling, and Time and success probability. Replay and tape forwarding are the word-RAM simulation obligations used here to express this construction.

import Definitions.hex_a3.hex_46.Def_DynApproxIdx_Main_PhaseReplay

namespace DynApproxIdx.Main

theorem phase_replay_simulation (c₀ : ℝ) (e₀ : ℕ) (hc₀ : 1 < c₀) :
    ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ (b K : ℝ) (d : ℕ) (R : DynBrooks.Program),
      0 < b → RestrictedIndex c₀ e₀ b R K d →
      ∃ (P : DynBrooks.Program) (C : ℝ) (cw : ℕ),
      ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ →
      ∀ w : ℕ, cw * widthReq k σ ≤ w → ∀ j : ℕ, j ≤ σ.length →
      ∃ X Y : PhaseReplay k σ d w (j - 1),
        (∀ (i : ℕ) (κ : QKind) (pat out : List ℕ) (ω : ℕ → BitVec w),
          j = i + 1 → σ[i]? = some (.qry κ pat) →
          opOutput P ω [k] (σ.map Op.words) j = some out →
          ∃ p, X.history[p]? = some (.qry κ pat) ∧ textAt X.history p = textAt σ i ∧
            opOutput R (X.tape ω) [k, prefixSize k σ X.start] (X.history.map Op.words) (p+1) =
              some out) ∧
        (∀ᵐ ω ∂(DynBrooks.coinMeasure w),
          phaseWithin c₀ e₀ K R k (prefixSize k σ X.start) X.history (X.tape ω) →
          phaseWithin c₀ e₀ K R k (prefixSize k σ Y.start) Y.history (Y.tape ω) →
          OpWithin c e C P ω k σ j) := by sorry

end DynApproxIdx.Main
