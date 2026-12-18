-- Prove2me | Theorems.hex_96.hex_7d.Thm_OracleDistill_lemma_20
-- name    : OracleDistill.lemma_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:52:09.678203+00:00
-- url     : https://prove2.me/theorems/967d0c16-9a83-5b7a-b24b-71cd4023cde9
-- title:
--   Lemma 20 — unique threshold pth ∈ (0,3/4) and its characterization
-- statement:
--   (Threshold equation; arXiv:2609.31596v1, Lemma 20, p. 56). Let constants `α, α_seq, h > 0, B ≥ 0, ν ≥ 0` satisfy (i) `0 < α < α_seq ≤ 1/2`, or (ii) `0 < α ≤ 1/2`, `α_seq = 1`, and `h + ν > B − 1`. Then there is a unique `p_th ∈ (0, 3/4)` solving `min{B + E₀, D(α_seq‖p_eff)} = h + ν` with `p_eff < α_seq` (C39), `p_eff` and `E₀` (over `[α, α_seq]`) at `p_th`. Moreover, a constant error rate `p ∈ (0, 3/4)` lies below `p_th` if and only if `p_eff ≤ α_seq` and `min{B + E₀, D(α_seq‖p_eff)} > h + ν` (C40), now at `p`. `thr` is defined as the supremum of the rates satisfying (C40); the statement asserts it is that unique solution.
--
--   Differences from the source:
--   - reading: the unique solution p_th of (C39) → thr α α_seq h B ν := sSup of the p ∈ (0, 3/4) satisfying (C40); the statement asserts that (C39) has a unique solution in (0,3/4), that thr is it, and the characterization; reason: reading R3: the threshold is defined independently of the lemma (pitfall: never by choice from the conclusion)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 20, p. 56

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 20** (Threshold equation; arXiv:2609.31596v1, Lemma 20, p. 56). Let constants
`α, α_seq, h > 0, B ≥ 0, ν ≥ 0` satisfy (i) `0 < α < α_seq ≤ 1/2`, or (ii) `0 < α ≤ 1/2`,
`α_seq = 1`, and `h + ν > B − 1`. Then there is a unique `p_th ∈ (0, 3/4)` solving
`min{B + E₀, D(α_seq‖p_eff)} = h + ν` with `p_eff < α_seq` (C39), `p_eff` and `E₀` (over
`[α, α_seq]`) at `p_th`. Moreover, a constant error rate `p ∈ (0, 3/4)` lies below `p_th` if and only
if `p_eff ≤ α_seq` and `min{B + E₀, D(α_seq‖p_eff)} > h + ν` (C40), now at `p`.

`thr` is defined as the supremum of the rates satisfying (C40); the statement asserts it is that
unique solution. -/
theorem lemma_20 (α αseq h B ν : ℝ) (hh : 0 < h) (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hcond : (0 < α ∧ α < αseq ∧ αseq ≤ 1 / 2) ∨ (0 < α ∧ α ≤ 1 / 2 ∧ αseq = 1 ∧ B - 1 < h + ν)) :
    (∃! p : ℝ, p ∈ Set.Ioo 0 (3 / 4) ∧ ThrSolves α αseq h B ν p) ∧
    thr α αseq h B ν ∈ Set.Ioo 0 (3 / 4) ∧ ThrSolves α αseq h B ν (thr α αseq h B ν) ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) (3 / 4), (p < thr α αseq h B ν ↔ BelowThr α αseq h B ν p) := by sorry

end OracleDistill
