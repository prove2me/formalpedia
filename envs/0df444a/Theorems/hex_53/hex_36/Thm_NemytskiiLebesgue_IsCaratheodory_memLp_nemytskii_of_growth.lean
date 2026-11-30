-- Prove2me | Theorems.hex_53.hex_36.Thm_NemytskiiLebesgue_IsCaratheodory_memLp_nemytskii_of_growth
-- name    : NemytskiiLebesgue.IsCaratheodory.memLp_nemytskii_of_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T18:34:01.436943+00:00
-- url     : https://prove2.me/theorems/53367047-2f0b-42c9-b18c-ea3917eb1092
-- title:
--   Is Caratheodory: mem Lp nemytskii of growth
-- statement:
--   The Is Caratheodory construction uses the mem Lp nemytskii of growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/NemytskiiLebesgue/Continuity.lean#L97-L111
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/NemytskiiLebesgue/Continuity.lean#L97-L111

module
public import Mathlib.MeasureTheory.Function.UnifTight
public import Definitions.hex_6d.hex_23.Def_LeanPool_NemytskiiLebesgue_Caratheodory
public import Definitions.hex_e6.hex_d6.Def_LeanPool_NemytskiiLebesgue_Continuity
set_option autoImplicit true
@[expose] public section
public section
open NemytskiiLebesgue
open scoped NemytskiiLebesgue
open MeasureTheory _root_.Filter
open scoped NNReal ENNReal Topology

theorem NemytskiiLebesgue.IsCaratheodory.memLp_nemytskii_of_growth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type*} [NormedAddCommGroup D]
    {F : Type*} [NormedAddCommGroup F]
    {f : Ω → D → F} (hf : IsCaratheodory f μ)
    {p : ℝ≥0∞} (h1p : 1 ≤ p) (hp : p ≠ ⊤)
    {q : ℝ≥0∞} (h1q : 1 ≤ q) (hq : q ≠ ⊤)
    {a : Ω → ℝ} (haq : MemLp a q μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hfaCpq : ∀ᵐ ω : Ω ∂μ, ∀ ξ : D, ‖f ω ξ‖ ≤ |a ω| + C * ‖ξ‖ ^ (p / q).toReal)
    {u : Ω → D} (hup : MemLp u p μ) :
    MemLp (fun ω : Ω => f ω (u ω)) q μ := by sorry
