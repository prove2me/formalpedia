-- Prove2me | Theorems.hex_92.hex_79.Thm_MinDegST_Red_edges_spec
-- name    : MinDegST.Red.edges_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T17:28:37.721118+00:00
-- url     : https://prove2.me/theorems/92793103-cb1e-5a8c-bbac-443a5316efcf
-- title:
--   Specification of the kept-forest-edge output loop
-- statement:
--   Given deletion marks and the forest edge list in memory, `edges` terminates within $30m+10$ steps and appends to the output buffer the forest edges that are not marked as deleted.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.4

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem edges_spec {n V D P O m w0 : ℕ} {dl : ℕ → ℕ} {es : List (ℕ × ℕ)} {pre : List ℕ}
    {σ : Regs} (E : EPre n V D P m dl es σ) (h22 : σ 22 = ((O + pre.length : ℕ) : ℤ))
    (hout : Seg σ O pre) (hP : 128 ≤ P) (hPD : P + 2 * m ≤ D) (hDO : D + n ≤ O) (hD : 128 ≤ D)
    (hV : O + pre.length + 2 * m + n + 10 ≤ V) (h111 : σ 111 = (P : ℤ)) (_hw : w0 = 0) :
    Runs V edges σ (fun t σ' => t ≤ 30 * m + 10 ∧
      (∀ a, a ≠ 22 → a ≠ 111 → a ≠ 113 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length →
        σ' a = σ a) ∧
      σ' 22 = ((O + (pre ++ pairs (kept dl es)).length : ℕ) : ℤ) ∧
      Seg σ' O (pre ++ pairs (kept dl es))) := by sorry

end MinDegST.Red
