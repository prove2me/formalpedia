-- Prove2me | Theorems.hex_ad.hex_5a.Thm_DynApproxIdx_Main_scheduled_word_ram_replay
-- name    : DynApproxIdx.Main.scheduled_word_ram_replay
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:28:21.746137+00:00
-- url     : https://prove2.me/theorems/ad5a9b11-ea33-5931-813a-2169bdadf4a4
-- title:
--   Deterministic word-RAM realization of phase replay with a bounded service quota
-- statement:
--   Fix $c_0>1$, a logarithmic exponent $e_0$, and a service quota that clears each phase's replay queue. Consider a fixed-scale RAM program $R$ with sufficient width and deterministic space bound $KsW(s)$ at every reachable step, where $W(s)=c_0^k(\log_2 s)^{k+e_0}/k!$. There is an unrestricted RAM wrapper, with an absolute bookkeeping exponent for these parameters, that runs the live and background histories at the host width using separately numbered virtual coin lanes.
--
--   For every fixed valid stream and external operation, the construction gives two active scheduled histories and a chronological coin route whose next address uses only previous answers and is always fresh. For every virtual bank, if the wrapper completes a query it forwards exactly the answer of the live copy to the same query on the same text. On banks where all the finite restricted runs terminate, the route can be extended after this operation to enumerate the remaining unused addresses. When both instances meet their lifetime budgets the wrapper meets the scale-specific charges. With live and background scales $s,t$, current size $n$, $L=\log_2 n$, output and pattern charge $Q$, and $M=2^k$ at initialization or $1$ afterward, these are
--   $$DL^p\bigl(1+M(W(s)+W(t))+Q(\log_2 s)^{e_0}\bigr),\qquad DL^p\bigl(1+n+sW(s)+tW(t)\bigr).$$
--   The implementation obligation includes producing the admissible replay histories, forwarding outputs, scheduling the simulation, and accounting for its RAM operations and live storage. Address enumeration after the operation is a mathematical extension of the route used in the coin coupling.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF 58–59), proof of Lemma 3.4. Rebuilding, Scheduling, Length and history, and Time and success probability, lines 2231–2303. The lane and route formulation specifies the deterministic RAM implementation needed for this proof-sketch.

import Definitions.hex_ad.hex_26.Def_DynApproxIdx_Main_ReplayWork

namespace DynApproxIdx.Main

theorem scheduled_word_ram_replay (c₀ : ℝ) (e₀ cap : ℕ) (hc₀ : 1 < c₀)
    (hservice : ∀ s initial, 2 ≤ s → initial ≤ 2*s → ∀ edits : ℕ → Bool,
      replayBacklog (phaseLength s) cap initial edits (phaseLength s) = 0) :
    ∃ p : ℕ, ∀ (K : ℝ) (d : ℕ) (R : DynBrooks.Program), 0 < K →
    (∀ k : ℕ, 1 ≤ k → ∀ s τ, RestrictedSeq k s τ → ∀ v : ℕ,
      d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ v →
      ∀ (η : ℕ → BitVec v) (i : ℕ), i ≤ τ.length → ∀ state,
      opStart R η [k,s] (τ.map Op.words) i = some state → ∀ a : ℕ,
      (a : ℕ∞) ≤ DynBrooks.time R η state →
      LeReal (usedCells (DynBrooks.run R η state a)) (K * s * scaleWork c₀ e₀ k s)) →
    ∃ (P : DynBrooks.Program) (D : ℝ) (cw : ℕ), 0 ≤ D ∧
      ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ →
      ∀ w : ℕ, cw * widthReq k σ ≤ w → ∀ j : ℕ, j ≤ σ.length →
      ∃ (X Y : ScheduledCopy k σ d w (j-1)) (f : DynBrooks.CoinRoute w),
        (∀ ω, Function.Injective (DynBrooks.routeAddr f ω)) ∧
        (∀ (i : ℕ) (κ : QKind) (pat out : List ℕ) (v : ℕ → BitVec w),
          j = i+1 → σ[i]? = some (.qry κ pat) →
          opOutput P (DynBrooks.routedRead f v) [k] (σ.map Op.words) j = some out →
          ∃ l, X.history[l]? = some (.qry κ pat) ∧ textAt X.history l = textAt σ i ∧
            opOutput R (laneWords X.tag v) [k,prefixSize k σ X.start] (X.history.map Op.words)
              (l+1) = some out) ∧
        ∀ v : ℕ → BitVec w, lanesFinish R k d w v →
          Function.Surjective (DynBrooks.routeAddr f (DynBrooks.routedRead f v)) ∧
          (let s := prefixSize k σ X.start
           let t := prefixSize k σ Y.start
           phaseWithin c₀ e₀ K R k s X.history (laneWords X.tag v) →
           phaseWithin c₀ e₀ K R k t Y.history (laneWords Y.tag v) →
           WithinBounds P (DynBrooks.routedRead f v) [k] (σ.map Op.words) j
             (replayTime c₀ e₀ p D k σ j s t) (replaySpace c₀ e₀ p D k σ j s t)) := by sorry

end DynApproxIdx.Main
