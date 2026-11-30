-- Prove2me | Theorems.hex_cb.hex_40.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CuspFormFieldDegree_CuspGeom_nonempty_of_wittIndex
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom.nonempty_of_wittIndex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:44:11.359535+00:00
-- url     : https://prove2.me/theorems/cb40974b-9d39-43e8-8639-3d9012e48020
-- title:
--   Cusp Geom: nonempty of witt Index
-- statement:
--   The Cusp Geom construction uses the nonempty of witt Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CuspFormNormData.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CuspFormNormData.lean#L133-L143

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open scoped TensorProduct ComplexOrder
open GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom
variable {D : D7} {j : Lift D.R} (c : CuspGeom D j)

theorem GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom.nonempty_of_wittIndex (h : wittIndex D j = rho j) : Nonempty (CuspGeom D j) := by sorry
