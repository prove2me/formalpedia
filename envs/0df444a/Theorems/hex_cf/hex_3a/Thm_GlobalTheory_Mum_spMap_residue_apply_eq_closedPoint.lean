-- Prove2me | Theorems.hex_cf.hex_3a.Thm_GlobalTheory_Mum_spMap_residue_apply_eq_closedPoint
-- name    : GlobalTheory.Mum.spMap_residue_apply_eq_closedPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:47:14.37319+00:00
-- url     : https://prove2.me/theorems/cf3ac135-3467-57df-9450-7f033a1245e0
-- title:
--   Mum: sp Map residue apply eq closed Point
-- statement:
--   The Mum construction uses the sp Map residue apply eq closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackIsoBaseChangeOverReducedClosedFibre.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackIsoBaseChangeOverReducedClosedFibre.lean#L18-L20

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_97.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFactorResidueFieldOfClosedPoint
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfIsIsoOnGeometricFibresOfSmoothStatement
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftImmersionOfReducedStatement
import Definitions.hex_f8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointRangeEqFixedGroupImageStatement
import Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackIsoBaseChangeOverReducedClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.spMap_residue_apply_eq_closedPoint (R : Type) [CommRing R] [IsLocalRing R] (w : Sp (ResidueField R)) :
    spMap (residue R) w = closedPoint R := by sorry
