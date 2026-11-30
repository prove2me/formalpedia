-- Prove2me | Theorems.hex_8e.hex_26.Thm_DifferentiableLines_Cpt_valR_eq_gm
-- name    : DifferentiableLines.Cpt.valR_eq_gm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:28:23.931878+00:00
-- url     : https://prove2.me/theorems/8e26d62d-b8d5-50d4-8425-39e06524ecff
-- title:
--   Cpt: val R eq gm
-- statement:
--   The Cpt construction uses the val R eq gm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/CompactSpaceOfIsProper.lean#L112-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/CompactSpaceOfIsProper.lean#L112-L135

import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceOfIsProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DifferentiableLines DifferentiableLines.Cpt
open AlgebraicGeometry CategoryTheory Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
variable {B : Type} (𝒰 : Ultrafilter B)
variable {X : Scheme.{0}} (e : B → (Sp ℂ ⟶ X))

theorem DifferentiableLines.Cpt.valR_eq_gm {U : X.Opens} (hU : IsAffineOpen U) (h : ∀ᶠ b in (𝒰 : Filter B), ⊤ ≤ e b ⁻¹ᵁ U)
    (z : Sp (K 𝒰) ⟶ X) (hz : ⊤ ≤ z ⁻¹ᵁ U) (H : ∀ f, valR z U f = gm 𝒰 e U f) (W : X.Opens) (hW : ⊤ ≤ z ⁻¹ᵁ W) :
    (∀ᶠ b in (𝒰 : Filter B), ⊤ ≤ e b ⁻¹ᵁ W) ∧ ∀ f, valR z W f = gm 𝒰 e W f := by sorry
