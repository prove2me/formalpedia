-- Prove2me | Theorems.hex_81.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtSkyscraper_cellMon_notMem_2eba1ee9ce7a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtSkyscraper_cellMon_notMem_2eba1ee9ce7a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:19:17.980137+00:00
-- url     : https://prove2.me/theorems/814d40df-f25b-5150-aff8-08a74bdc563f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Skyscraper cell Mon not Mem 2eba1ee9ce7a: P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Skyscraper cell Mon not Mem 2eba1ee9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Skyscraper cell Mon not Mem 2eba1ee9ce7a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Skyscraper cell Mon not Mem 2eba1ee9ce7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PClosedPtSkyscraper.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PClosedPtSkyscraper.lean#L19-L27

import Mathlib
import Definitions.hex_7e.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtSkyscraper
import Definitions.hex_de.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtChartUnit
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_e9.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PClosedPtSkyscraper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ClosedPtSkyscraper
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtSkyscraper_cellMon_notMem_2eba1ee9ce7a {P : Ideal (MRingOver S ι)} (hP : P.IsPrime) {J : ∀ k, Finset (ι k)}
    (hJ : ∀ k, ∀ i ∈ J k, (X ⟨k, i⟩ : MRingOver S ι) ∉ P) {u : MRingOver S ι} (hu : u ∈ KH.cellMon S J) :
    u ∉ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ClosedPtSkyscraper».«cellMon_notMem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtSkyscraper_cellMon_notMem_2eba1ee9ce7a
