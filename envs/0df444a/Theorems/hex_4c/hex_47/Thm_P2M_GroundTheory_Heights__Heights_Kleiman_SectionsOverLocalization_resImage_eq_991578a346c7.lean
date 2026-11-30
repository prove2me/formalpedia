-- Prove2me | Theorems.hex_4c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resImage_eq_991578a346c7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resImage_eq_991578a346c7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:33:52.208705+00:00
-- url     : https://prove2.me/theorems/4c47e243-3605-5ad5-a702-8fb747af61c9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization res Image eq 991578a346c7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization res Image eq 991578a346c7
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization res Image eq 991578a346c7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization res Image eq 991578a346c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CoeNeZeroOfNotMem.lean#L164-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CoeNeZeroOfNotMem.lean#L164-L172

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
noncomputable section
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
  (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [hp : p.IsPrime]
open IndefiniteRowSideFullHecke.Kleiman2 (ResField residue resImage)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resImage_eq_991578a346c7 (z : Subring Ω) (hz : z ≤ locIn (chartRingOver S y c) p) :
    resImage S y c p z = {v | ∃ u : locIn (chartRingOver S y c) p, (u : Ω) ∈ z ∧ v = resMap y c p u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«resImage_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resImage_eq_991578a346c7
