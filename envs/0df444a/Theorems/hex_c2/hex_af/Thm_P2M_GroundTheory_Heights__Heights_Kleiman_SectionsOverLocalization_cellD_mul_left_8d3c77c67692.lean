-- Prove2me | Theorems.hex_c2.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellD_mul_left_8d3c77c67692
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellD_mul_left_8d3c77c67692
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:38.89136+00:00
-- url     : https://prove2.me/theorems/c2af8636-f874-5ddb-93bc-a9a41289b11a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell D mul left 8d3c77c67692: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell D mul left 8d3c77c67692
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell D mul left 8d3c77c67692 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell D mul left 8d3c77c67692 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellDMulLeft.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellDMulLeft.lean#L7-L21

import Mathlib
import Definitions.hex_78.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellLocSys
import Definitions.hex_b5.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellDMulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellD_mul_left_8d3c77c67692 (S : Type) [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (n : ℕ) (r : Ω)
    (t : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι n → Ω) :
    cellD S y n (fun I => r * t I) = fun J => r * cellD S y n t J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«cellD_mul_left» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellD_mul_left_8d3c77c67692
