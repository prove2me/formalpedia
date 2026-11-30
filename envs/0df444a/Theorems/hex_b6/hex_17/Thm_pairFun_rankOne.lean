-- Prove2me | Theorems.hex_b6.hex_17.Thm_pairFun_rankOne
-- name    : pairFun_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:44:00.660509+00:00
-- url     : https://prove2.me/theorems/b61746eb-5932-5148-9cc6-eca1876eb779
-- title:
--   pair Fun rank One: pair Fun rank One
-- statement:
--   The pair Fun rank One construction uses the pair Fun rank One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L997-L1001
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L997-L1001

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem pairFun_rankOne {n : ℕ} (u v : Fin n → L2N) (ω : Fin n → ℂ) (a : L2N) :
    pairFun u v ω (rankOne a) = ∑ i, ω i * (⟪u i, a⟫_ℂ * ⟪a, v i⟫_ℂ) := by sorry
