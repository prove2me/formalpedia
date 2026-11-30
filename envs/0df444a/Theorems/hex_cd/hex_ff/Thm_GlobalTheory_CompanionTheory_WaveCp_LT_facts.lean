-- Prove2me | Theorems.hex_cd.hex_ff.Thm_GlobalTheory_CompanionTheory_WaveCp_LT_facts
-- name    : GlobalTheory.CompanionTheory.WaveCp.LT_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:30.463454+00:00
-- url     : https://prove2.me/theorems/cdffee97-9c41-5d53-8924-4e837d597eb3
-- title:
--   Wave Cp: LT facts
-- statement:
--   The Wave Cp construction uses the LT facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LTLTInv.lean#L36-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LTLTInv.lean#L36-L60

import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveCp.LT_facts (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : G n) :
    (LT μ x : Lp V 2 μ →L[ℂ] Lp V 2 μ) * LT μ x⁻¹ = 1 ∧
    (∀ u v : Lp V 2 μ, ⟪LT μ x u, v⟫_ℂ = ⟪u, LT μ x⁻¹ v⟫_ℂ) ∧
    ∀ f : Mat n → V, MemLp (fun y : G n => f y.val) 2 μ → LT μ x (toL μ f) = toL μ (transl x f) := by sorry
