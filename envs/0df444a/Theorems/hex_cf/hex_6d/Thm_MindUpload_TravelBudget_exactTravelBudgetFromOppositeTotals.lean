-- Prove2me | Theorems.hex_cf.hex_6d.Thm_MindUpload_TravelBudget_exactTravelBudgetFromOppositeTotals
-- name    : MindUpload.TravelBudget.exactTravelBudgetFromOppositeTotals
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T06:33:00.772878+00:00
-- url     : https://prove2.me/theorems/cf6dd5ca-5bcc-5e67-8a4a-3a782e1f7c30
-- title:
--   Exact consistency of cumulative rise and fall in a bounded-step trace
-- statement:
--   A held-out simulation trace records a scalar integer state on $T+1$ consecutive ticks. An update can raise or lower the state by at most $C\ge 1$ units, or leave it unchanged. The stored summary reports total rise $P$ (the sum of positive increments) and total fall $Q$ (the sum of the magnitudes of negative increments). When the summary instead gives net displacement and total absolute variation, these equal $P-Q$ and $P+Q$, respectively.
--
--   Prove that a trace with exactly $T$ updates and the reported totals exists if and only if
--   $$
--   \left\lceil \frac{P}{C}\right\rceil+\left\lceil \frac{Q}{C}\right\rceil\le T.
--   $$
--   For example, three updates of capacity four cannot produce total rise five and total fall five, even though their combined ten units fit within the twelve-unit aggregate capacity. The audit assumes no constraints on intermediate state values or on the order of increases and decreases; it is an exact consistency check on the summary, not a reconstruction of the missing trace or evidence of biological fidelity.
--
--   In the formalization, increasing and decreasing slots are counted separately, and unused slots can be padded with zero updates.
-- source:
--   https://mind-upload.com/science.html

import Mathlib.Data.Nat.Basic

namespace MindUpload.TravelBudget

inductive Travel (cap : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Travel cap 0 0 0 0
  | up {u d p q x : ℕ} : x ≤ cap → Travel cap u d p q →
      Travel cap (u+1) d (p+x) q
  | down {u d p q x : ℕ} : x ≤ cap → Travel cap u d p q →
      Travel cap u (d+1) p (q+x)

def slots (amount cap : ℕ) : ℕ := (amount + cap - 1) / cap

theorem exactTravelBudgetFromOppositeTotals (cap ticks rise fall : ℕ) (hc : 0 < cap) :
    (∃ u d : ℕ, u+d ≤ ticks ∧ Travel cap u d rise fall) ↔
      slots rise cap + slots fall cap ≤ ticks := by sorry
end MindUpload.TravelBudget
