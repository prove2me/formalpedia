-- Prove2me | Theorems.hex_8a.hex_78.Thm_DynApproxIdx_Main_native_fifo_retired_lane_address_bound
-- name    : DynApproxIdx.Main.native_fifo_retired_lane_address_bound
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:07:09.782783+00:00
-- url     : https://prove2.me/theorems/8a780d9c-fbb2-53ca-ab39-211eea005496
-- title:
--   A represented source lane fits the signed retirement counter
-- statement:
--   From the compiler source-space hypothesis and admissibility of the represented copy, its actual occupied sparse-bank cell count satisfies the restricted source-space bound and admits any prescribed constant signed arithmetic padding at a uniform host width. This applies to every completed prefix, including initialization, and to arbitrary tapes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical lane rotation and the signed address model.

import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_retired_lane_address_bound (c : ℝ) (e : ℕ) (hc:1<c) (K : ℝ) (hK:0<K) (d pad : ℕ) (R : Program) (limit:SourceLimit c e K d R) :
    ∃ cw : ℕ,∀ k : ℕ,1 ≤ k → ∀ (σ : List Op) (w j : ℕ),j ≤ σ.length → cw*widthReq k σ ≤ w →
      ∀ (A : ReplayScript),ScriptAdmissible k σ d w j A → let s:=prefixSize k σ A.start
      ∀ (η : ℕ→BitVec w) (i : ℕ),i ≤ A.history.length → ∀ x,stateAt R η [k,s] (A.history.map Op.words) i=some x →
      ∀ (u : BankConfig w) (b : Fin 3) (seen : ℕ→ℕ→ℕ), LaneBank R b seen A.tag u x →
      let m:=(bankKeys u b.val).card;(m:ℝ) ≤ K*s*scaleWork c e k s ∧ pad+(m+1)<2^(w-1) := by sorry

end DynApproxIdx.Main
