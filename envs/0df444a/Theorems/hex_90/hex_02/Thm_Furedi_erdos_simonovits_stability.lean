-- Prove2me | Theorems.hex_90.hex_02.Thm_Furedi_erdos_simonovits_stability
-- name    : Furedi.erdos_simonovits_stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:11.38961+00:00
-- url     : https://prove2.me/theorems/90022f82-1fd7-5927-b382-ad82af087f6b
-- title:
--   Furedi: erdos simonovits stability
-- statement:
--   **Erdős–Simonovits stability theorem for cliques** (Erdős 1967, Simonovits 1968), in the
--   form obtained from Füredi's theorem: for every `ε > 0` there is `δ > 0` such that every
--   `K_{p+1}`-free graph on `n` vertices with at least `(1 - 1/p) n² / 2 - δ n²` edges differs from
--   some complete `p`-partite graph on the same vertices in at most `ε n²` edges.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L255-L284
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L255-L284

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem Furedi.erdos_simonovits_stability {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.CliqueFree (p + 1) →
      (1 - 1 / (p : ℝ)) * (card W : ℝ) ^ 2 / 2 - δ * (card W : ℝ) ^ 2 ≤ G.edgeSet.ncard →
      ∃ f : W → Fin p,
        ((symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard : ℝ) ≤
          ε * (card W : ℝ) ^ 2 := by sorry
