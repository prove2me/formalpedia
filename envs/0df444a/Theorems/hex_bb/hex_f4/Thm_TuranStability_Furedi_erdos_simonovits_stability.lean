-- Prove2me | Theorems.hex_bb.hex_f4.Thm_TuranStability_Furedi_erdos_simonovits_stability
-- name    : TuranStability.Furedi.erdos_simonovits_stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:47:07.753356+00:00
-- url     : https://prove2.me/theorems/bbf4e9c6-a50e-52d5-8ddf-75f5935fd734
-- title:
--   Furedi: erdos simonovits stability
-- statement:
--   **Erdős–Simonovits stability theorem for cliques** (Erdős 1967, Simonovits 1968), in the
--   form obtained from Füredi's theorem: for every `ε > 0` there is `δ > 0` such that every
--   `K_{p+1}`-free graph on `n` vertices with at least `(1 - 1/p) n² / 2 - δ n²` edges differs from
--   some complete `p`-partite graph on the same vertices in at most `ε n²` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L255-L284
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L255-L284

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem TuranStability.Furedi.erdos_simonovits_stability {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.CliqueFree (p + 1) →
      (1 - 1 / (p : ℝ)) * (card W : ℝ) ^ 2 / 2 - δ * (card W : ℝ) ^ 2 ≤ G.edgeSet.ncard →
      ∃ f : W → Fin p,
        ((symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard : ℝ) ≤
          ε * (card W : ℝ) ^ 2 := by sorry

alias «Furedi».«erdos_simonovits_stability» := TuranStability.Furedi.erdos_simonovits_stability
