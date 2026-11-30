-- Prove2me | Theorems.hex_72.hex_39.Thm_HighDimSteinerSpanners_Proofs_Projection_thm_2_1a_proof
-- name    : HighDimSteinerSpanners.Proofs.Projection.thm_2_1a_proof
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:48:02.201251+00:00
-- url     : https://prove2.me/theorems/72395506-a722-46e8-b805-db7743ab573e
-- title:
--   Projection: thm 2 1a proof
-- statement:
--   **Theorem 2.1(a) (Metric Nearest-Terminal Projection, Module 1)**
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/SteinerSpanners/Projection.lean#L143-L329
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/SteinerSpanners/Projection.lean#L143-L329

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Definitions.hex_3d.hex_0f.Def_LeanPool_SteinerSpanners_Defs
public import Definitions.hex_60.hex_83.Def_LeanPool_SteinerSpanners_Geometry
public import Definitions.hex_b2.hex_3d.Def_LeanPool_SteinerSpanners_Projection
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open HighDimSteinerSpanners
open HighDimSteinerSpanners HighDimSteinerSpanners.Proofs HighDimSteinerSpanners.Proofs.Projection

theorem HighDimSteinerSpanners.Proofs.Projection.thm_2_1a_proof :
    ∀ (P : Type) [MetricSpace P] [Fintype P],
      2 ≤ Fintype.card P →
      ∀ (C r : ℝ), 1 ≤ C → 0 < r →
        ∀ (S : Type) [Fintype S]
          (H : SimpleGraph (P ⊕ S)) (w : Sym2 (P ⊕ S) → ℝ),
          IsGeneralNonMetricSteinerSpanner C H w →
          ∃ G_hat : SimpleGraph P,
            Nat.card G_hat.edgeSet ≤ Nat.card H.edgeSet ∧
            (∀ a b : P, G_hat.Adj a b → 0 < dist a b ∧ dist a b ≤ C * r) ∧
            (∀ x y : P, 0 < dist x y → dist x y ≤ r →
              ∃ q : G_hat.Walk x y, q.IsPath ∧ ∀ z ∈ q.support, dist x z ≤ C * r) := by sorry
