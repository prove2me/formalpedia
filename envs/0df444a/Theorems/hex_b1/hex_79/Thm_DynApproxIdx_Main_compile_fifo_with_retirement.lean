-- Prove2me | Theorems.hex_b1.hex_79.Thm_DynApproxIdx_Main_compile_fifo_with_retirement
-- name    : DynApproxIdx.Main.compile_fifo_with_retirement
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:20:43.810058+00:00
-- url     : https://prove2.me/theorems/b1799e3b-9657-527d-91b1-a0f2bd22598f
-- title:
--   Compile FIFO replay with an explicit sweep of the outgoing copy’s storage
-- statement:
--   Compile the two canonical replay scripts of Appendix A to one finite word-RAM program for all inputs and sufficient word widths. The FIFO schedule delivers the specified transcript at a switch. A strided erase routine is available for clearing storage. On every chronological tape actual coin requests are fresh; completed live query outputs agree with the simulated program on each compatible virtual bank. Requests stop when the finite virtual runs all terminate.
--
--   Let $b$ be the scale of the copy retired at the most recent switch, $t$ the new scale, and $q=\lceil t/8\rceil$. Its measured arena footprint $m$ is bounded by $H(1+b+KbW(b))$ using the source program’s deterministic all-tapes space guarantee. Put $z_r=\min(m,r(1+\lfloor m/q\rfloor))$. If the operation follows $r$ rounds of this phase, the simulation may retain the $m-z_r$ unswept slots and spend time clearing $z_{r+1}-z_r$ slots.
--
--   For active edit bounds $U,V\ge K$, current live query time $U+Q$, initialization budgets $Ks,Kt$, and active cell bounds $S,T$, the respective host time and space budgets are
--   $$C(\log_2 n)^p(1+M(U+V)+Q+z_{r+1}-z_r),\qquad C(\log_2 n)^p(1+n+S+T+m-z_r).$$
--   Here $M=2^k$ during initialization and $1$ afterward. Actual assembly of the scheduler, input/output forwarding, sparse simulated memories and address allocation are part of this theorem.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Scheduling, lines 2256–2269, Time and success probability, lines 2286–2303, and §3.2. Explicit incremental reclamation is needed for DynBrooks_Machine's nonzero-cell space model.

import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep
import Definitions.hex_da.hex_8a.Def_DynBrooks_PartialCoinTrace

namespace DynApproxIdx.Main

theorem compile_fifo_with_retirement (c₀ : ℝ) (e₀ cap : ℕ) (hc₀ : 1 < c₀)
    (herase : EraseBlockSpec)
    (hflush : ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ u ≤ σ.length,
      let q := phaseLength (prefixSize k σ u)
      replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[])) :
    ∃ p : ℕ, ∀ (K : ℝ) (d : ℕ) (R : DynBrooks.Program), 0 < K →
    (∀ k : ℕ, 1 ≤ k → ∀ s τ, RestrictedSeq k s τ → ∀ v : ℕ,
      d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ v →
      ∀ (η : ℕ → BitVec v) (i : ℕ), i ≤ τ.length → ∀ state,
      opStart R η [k,s] (τ.map Op.words) i = some state → ∀ a : ℕ,
      (a : ℕ∞) ≤ DynBrooks.time R η state →
      LeReal (usedCells (DynBrooks.run R η state a)) (K * s * scaleWork c₀ e₀ k s)) →
    ∃ (P : DynBrooks.Program) (C H : ℝ) (cw : ℕ), 0 ≤ C ∧ 0 ≤ H ∧
      ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ →
      ∀ w : ℕ, cw * widthReq k σ ≤ w → ∀ j ≤ σ.length,
      let A := liveScript k σ j
      let B := backgroundScript k σ j
      let s := prefixSize k σ A.start
      let t := prefixSize k σ B.start
      let b := retiringScale k σ B.start
      let q := phaseLength t
      let round := j-1-B.start
      ScriptAdmissible k σ d w (j-1) A → ScriptAdmissible k σ d w (j-1) B →
      ∃ g : DynBrooks.CoinDemand w, DynBrooks.FreshDemand g ∧
        ∀ ω v, DynBrooks.DemandMatches g ω v →
          (∀ i κ pat out, j = i+1 → σ[i]? = some (.qry κ pat) →
            opOutput P ω [k] (σ.map Op.words) j = some out →
            opOutput R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length = some out) ∧
          (lanesFinish R k d w v →
            (∃ n, DynBrooks.demandAt g ω n = none) ∧
            ∃ m : ℕ, (m : ℝ) ≤ H*(1+b+K*b*scaleWork c₀ e₀ k b) ∧
            ∀ U V Q S T : ℝ, K ≤ U → K ≤ V → 0 ≤ Q →
              ReplayJobBounds R (laneWords A.tag v) k s A.history (K*s) U S →
              ReplayJobBounds R (laneWords B.tag v) k t B.history (K*t) V T →
              (∀ i κ pat, j = i+1 → σ[i]? = some (.qry κ pat) →
                LeReal (opTime R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length) (U+Q)) →
              WithinBounds P ω [k] (σ.map Op.words) j
                (C * logN k σ j ^ p * (1 + (if j=0 then (2:ℝ)^k else 1)*(U+V) + Q +
                  ((sweptSlots m q (round+1) - sweptSlots m q round : ℕ) : ℝ)))
                (C * logN k σ j ^ p * (1 + (nAt k σ j : ℝ) + S + T + ((m-sweptSlots m q round : ℕ) : ℝ)))) := by sorry

end DynApproxIdx.Main
