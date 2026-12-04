-- Prove2me | Theorems.hex_7c.hex_36.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_equiv_model_ff7b7c46bbe0
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_equiv_model_ff7b7c46bbe0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:47.460446+00:00
-- url     : https://prove2.me/theorems/7c368fc8-ce09-4181-bb25-5e3835423ca2
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degrees Q equiv model ff7b7c46bbe0: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degrees Q equiv mo
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degrees Q equiv model ff7b7c46bbe0 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degrees Q equiv model ff7b7c46bbe0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/NotIsArithVarNoBlocks.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/NotIsArithVarNoBlocks.lean#L66-L68

import Mathlib
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_36.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsArithVarNoBlocks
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_equiv_model_ff7b7c46bbe0 (hI : IntBridge.Statement) (hR : ResComps.Statement) :
    GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement ↔ DegreesQModel.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Inter».«DegreesQ».«equiv_model» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_equiv_model_ff7b7c46bbe0
