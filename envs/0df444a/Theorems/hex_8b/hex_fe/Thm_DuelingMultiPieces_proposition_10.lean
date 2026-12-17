-- Prove2me | Theorems.hex_8b.hex_fe.Thm_DuelingMultiPieces_proposition_10
-- name    : DuelingMultiPieces.proposition_10
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:18.478183+00:00
-- url     : https://prove2.me/theorems/8bfeba7f-d841-5165-8c35-d952b6704263
-- title:
--   Proposition 10 — a deterministic RW protocol with O(k/ε) queries for ε-Stackelberg k-cuts
-- statement:
--   There is an absolute constant $C>0$ such that for every $k\ge1$ and $\varepsilon>0$ there is a deterministic Robertson–Webb protocol which, on every input of densities $v_A\in V(\delta_A,\Delta_A)$, $v_B\in V(\delta_B,\Delta_B)$ (any positive constants), outputs an ε-Stackelberg k-cut allocation and asks at most $C(k/\varepsilon+1)$ queries.
--
--   Differences from the source:
--   - generalization: query complexity on the model's class V(δ,Δ) → one protocol, independent of the density bounds, correct for all positive bounded densities (Alice and Bob in possibly different classes); reason: the paper's protocol (Cut_A(j/n), Eval_B, exhaustive search over grid k-cuts, p. 51) uses no density bound; specializing δ_A = δ_B = δ, Δ_A = Δ_B = Δ gives the source
--   - reading: O(k/ε) → C·(k/ε + 1) with an absolute C, for every ε > 0; reason: for ε ≤ 1 the +1 is dominated by k/ε; for ε ≥ 1/2 the task is envy-freeness, which still needs at least one query, so a pure C·k/ε bound cannot hold as ε → ∞
--   - encoding: k-cut game (k ∈ ℕ*) → k ≥ 1; reason: Lean convention; k ∈ ℕ* (p. 3)
--   - encoding: RW protocol: Cut_i(α), Eval_i(y) on established cut points, output demarcated by discovered cut points → decision tree Protocol k; 0 and 1 established from the start; a query with α ∉ [0,1], an unestablished index or a non-monotone output counts as failure; reason: Lean convention; the cake's endpoints are known to every protocol, and invalid queries are outside the model
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 10, p. 51

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_28.hex_9e.Def_DuelingMultiPieces_RWModel

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 10** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 10, p. 51). The query complexity of finding an
ε-Stackelberg cut in the k-cut game is `O(k/ε)`.

**Formalization Note.** Deterministic query complexity: there is one deterministic RW protocol
(for each `k ≥ 1` and `ε > 0`) that outputs an ε-Stackelberg k-cut allocation on every input and
asks at most `C·(k/ε + 1)` queries, with an absolute constant `C`. The protocol does not depend on
the density bounds: it works for all positive bounded densities of Alice and Bob. The additive
`+ 1` covers `ε ≥ 1/2`, where ε-Stackelberg reduces to envy-freeness, which still needs queries; for
`ε ≤ 1` it is dominated by `k/ε`. -/
theorem proposition_10 :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ P : Protocol k,
      ∀ δA ΔA δB ΔB : ℝ, 0 < δA → δA ≤ ΔA → 0 < δB → δB ≤ ΔB →
        ∀ vA vB : ℝ → ℝ, IsDensity δA ΔA vA → IsDensity δB ΔB vB →
          Succeeds P ε vA vB ∧ (numQueries P vA vB : ℝ) ≤ C * ((k : ℝ) / ε + 1) := by sorry

end DuelingMultiPieces
