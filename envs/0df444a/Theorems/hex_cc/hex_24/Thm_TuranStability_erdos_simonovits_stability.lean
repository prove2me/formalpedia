-- Prove2me | Theorems.hex_cc.hex_24.Thm_TuranStability_erdos_simonovits_stability
-- name    : TuranStability.erdos_simonovits_stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:14.262313+00:00
-- url     : https://prove2.me/theorems/cc24d890-e005-516a-8c13-1ea0529d39a1
-- title:
--   Turan Stability: erdos simonovits stability
-- statement:
--   **Erdős–Simonovits stability theorem for cliques** (Erdős 1967, Simonovits 1968), in the
--   form obtained from Füredi's theorem: for every `ε > 0` there is `δ > 0` such that every
--   `K_{p+1}`-free graph on `n` vertices with at least `(1 - 1/p) n² / 2 - δ n²` edges differs from
--   some complete `p`-partite graph on the same vertices in at most `ε n²` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L63-L69
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L63-L69

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_bb.hex_f4.Thm_TuranStability_Furedi_erdos_simonovits_stability

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {V : Type*} [Fintype V]

theorem TuranStability.erdos_simonovits_stability {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.CliqueFree (p + 1) →
      (1 - 1 / (p : ℝ)) * (card W : ℝ) ^ 2 / 2 - δ * (card W : ℝ) ^ 2 ≤ G.edgeSet.ncard →
      ∃ f : W → Fin p,
        ((symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard : ℝ) ≤
          ε * (card W : ℝ) ^ 2 := by sorry
