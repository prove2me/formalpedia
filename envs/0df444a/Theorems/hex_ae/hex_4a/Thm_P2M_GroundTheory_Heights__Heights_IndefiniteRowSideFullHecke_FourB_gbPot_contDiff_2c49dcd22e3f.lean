-- Prove2me | Theorems.hex_ae.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FourB_gbPot_contDiff_2c49dcd22e3f
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FourB_gbPot_contDiff_2c49dcd22e3f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T03:25:23.345596+00:00
-- url     : https://prove2.me/theorems/ae4ae60d-6ec7-5015-b982-c04002722a6d
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Four B gb Pot cont Diff 2c49dcd22e3f: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Four B gb Pot cont Diff 2c49
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Four B gb Pot cont Diff 2c49dcd22e3f construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Four B gb Pot cont Diff 2c49dcd22e3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/LeviFormGbPotOne.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/LeviFormGbPotOne.lean#L81-L90

import Mathlib
import Definitions.hex_9f.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsSemipositiveOn
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_3b.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_LeviFormGbPotOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FourB
open MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo
open scoped ENNReal ComplexOrder

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FourB_gbPot_contDiff_2c49dcd22e3f : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbPot (D := 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«FourB».«gbPot_contDiff» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FourB_gbPot_contDiff_2c49dcd22e3f
