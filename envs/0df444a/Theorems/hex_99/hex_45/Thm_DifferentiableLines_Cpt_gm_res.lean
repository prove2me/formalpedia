-- Prove2me | Theorems.hex_99.hex_45.Thm_DifferentiableLines_Cpt_gm_res
-- name    : DifferentiableLines.Cpt.gm_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:15:39.406359+00:00
-- url     : https://prove2.me/theorems/99454513-b5e6-5ab4-88dd-c41dc396d33b
-- title:
--   Cpt: gm res
-- statement:
--   The Cpt construction uses the gm res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/CompactSpaceOfIsProper.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/CompactSpaceOfIsProper.lean#L108-L110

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

theorem DifferentiableLines.Cpt.gm_res {W W' : X.Opens} (i : W' ≤ W) (h : ∀ᶠ b in (𝒰 : Filter B), ⊤ ≤ e b ⁻¹ᵁ W') (f : Γ(X, W)) :
    gm 𝒰 e W' ((X.presheaf.map (homOfLE i).op).hom f) = gm 𝒰 e W f := by sorry
