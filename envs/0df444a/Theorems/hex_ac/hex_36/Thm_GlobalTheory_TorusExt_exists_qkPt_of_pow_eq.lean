-- Prove2me | Theorems.hex_ac.hex_36.Thm_GlobalTheory_TorusExt_exists_qkPt_of_pow_eq
-- name    : GlobalTheory.TorusExt.exists_qkPt_of_pow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:29.091358+00:00
-- url     : https://prove2.me/theorems/ac368c99-2f16-453f-b164-3ef38dd0a1e0
-- title:
--   Torus Ext: exists qk Pt of pow eq
-- statement:
--   The Torus Ext construction uses the exists qk Pt of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowEqOfBaseChange.lean#L366-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowEqOfBaseChange.lean#L366-L369

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable [IsAlgClosed F] {n : ℕ}

theorem GlobalTheory.TorusExt.exists_qkPt_of_pow_eq (hB : D.TauBimult) (hn : n ≠ 0) (y : D.X) {b : TF (R := R) F ⟶ D.P.A}
    (hb : b ^ n = DegPre.cF D F y) : ∃ q : QkPt D F n, q.y = y ∧ q.g.b = b := by sorry
