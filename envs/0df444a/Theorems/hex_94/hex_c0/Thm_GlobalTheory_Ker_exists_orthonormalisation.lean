-- Prove2me | Theorems.hex_94.hex_c0.Thm_GlobalTheory_Ker_exists_orthonormalisation
-- name    : GlobalTheory.Ker.exists_orthonormalisation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:50.389127+00:00
-- url     : https://prove2.me/theorems/94c06d9e-9e81-5975-96e4-47393c181576
-- title:
--   Ker: exists orthonormalisation
-- statement:
--   The Ker construction uses the exists orthonormalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsOrthonormalisation.lean#L75-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsOrthonormalisation.lean#L75-L257

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_bd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTransportHermitianFrameChartMeasure
import Definitions.hex_c5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsOrthonormalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.Ker
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate ComplexOrder Real Classical

theorem GlobalTheory.Ker.exists_orthonormalisation : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r), ∃ o b : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r, ContinuousOn o X.dom ∧ ContinuousOn b X.dom ∧ (∀ x ∈ X.dom, _root_.GlobalTheory.Ker.IsONFr X (o x) ∧ b x ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r ∧ x = _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul (o x) (b x) ∧ (∀ (τ : X.Ψ) (i : Fin r), ‖b x τ i i‖ ^ 2 = ‖_root_.ReciprocityTheory.ChartRestriction.G.FD.dmin X.Gm x τ i.succ / _root_.ReciprocityTheory.ChartRestriction.G.FD.dmin X.Gm x τ i.castSucc‖) ∧ ∀ u : X.Ψ → Matrix (Fin r) (Fin r) ℂ, (∀ (τ : X.Ψ) v w, _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ.1 X.Gm (u τ *ᵥ v) (u τ *ᵥ w) = _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ.1 X.Gm v w) → X.lmulC u x ∈ X.dom ∧ o (X.lmulC u x) = X.lmulC u (o x)) ∧ ∃ δ : ℝ, 0 < δ ∧ _root_.GlobalTheory.SW.slab X δ ⊆ X.dom ∧ ∃ C : ℝ, ∀ x ∈ _root_.GlobalTheory.SW.slab X δ, ∀ τ i j, ‖b x τ i j‖ ≤ C ∧ C⁻¹ ≤ ‖b x τ i i‖ := by sorry
