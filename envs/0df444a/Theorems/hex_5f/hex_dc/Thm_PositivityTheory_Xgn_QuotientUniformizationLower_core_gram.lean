-- Prove2me | Theorems.hex_5f.hex_dc.Thm_PositivityTheory_Xgn_QuotientUniformizationLower_core_gram
-- name    : PositivityTheory.Xgn.QuotientUniformizationLower.core_gram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:13:26.877376+00:00
-- url     : https://prove2.me/theorems/5fdc599c-6610-5634-8e27-8b781c81dec3
-- title:
--   Quotient Uniformization Lower: core gram
-- statement:
--   The Quotient Uniformization Lower construction uses the core gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/QuotientUniformizationLower.lean#L14-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/QuotientUniformizationLower.lean#L14-L72

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_c5.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPushAlongMap
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_28.hex_3c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationLower
open scoped ComplexOrder

theorem PositivityTheory.Xgn.QuotientUniformizationLower.core_gram {V : Type} [AddCommGroup V] [Module ℂ V] (core : InnerProductSpace.Core ℂ V) {N : ℕ}
    (b : Fin N → V) (Γ : Matrix (Fin N) (Fin N) ℂ) (hΓ : ∀ i j, Γ i j = core.inner (b i) (b j)) :
    (LinearIndependent ℂ b → Γ.PosDef) ∧
      ∀ c : Fin N → ℂ, star c ⬝ᵥ (Γ *ᵥ c) = core.inner (∑ i, c i • b i) (∑ i, c i • b i) := by sorry
