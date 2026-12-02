-- Prove2me | Theorems.hex_bc.hex_92.Thm_SurrealSumMission_probability_vitali_infinitesimal
-- name    : SurrealSumMission_probability_vitali_infinitesimal
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:18:19.306484+00:00
-- url     : https://prove2.me/theorems/bc92557c-a41a-5a32-9a6e-e4c4c63ad88f
-- title:
--   A Vitali set has infinitesimal positive measure
-- statement:
--   Conjecture: if a Vitali-type set $V$ has countably many pairwise disjoint translates $T_iV$ covering the whole space, all with the same measure by translation invariance, then $\mu(V)$ is a strictly positive infinitesimal. The countable additivity axiom gives $1=\mu(\Omega)=\sum_i \mu(T_iV)=\omega\cdot\mu(V)$, hence $\mu(V)=1/\omega$. This assigns a definite infinitesimal measure to a set that has no Lebesgue measure.
-- source:
--   Conjectures proposed by the mission owner for using a surreal infinite sum as a non-euclidean probability.

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike
import Definitions.hex_10.hex_2e.Def_SurrealSumMission_SurrealProbability

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem SurrealSumMission_probability_vitali_infinitesimal
    (Ω : Type*) (μ : SurrealSumMission_SurrealProbability F Ω)
    (hS : SurrealSumMission_IsSurrealSum F μ.S)
    (hω : μ.S.S (fun _ => (1 : F)) = SurrealSumMission_omega F)
    (V : Set Ω) (T : ℕ → Ω → Ω)
    (hdisj : Pairwise (fun i j => Disjoint (T i '' V) (T j '' V)))
    (hcover : (⋃ i, T i '' V) = Set.univ)
    (hinv : ∀ i, μ.P (T i '' V) = μ.P V) :
    0 < μ.P V ∧ SurrealSumMission_IsInfinitesimal F (μ.P V) := by sorry
