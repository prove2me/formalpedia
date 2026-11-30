-- Prove2me | Theorems.hex_db.hex_1e.Thm_GlobalTheory_Twist_coord_coord_divHom_app
-- name    : GlobalTheory.Twist.coord_coord_divHom_app
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:56:52.534605+00:00
-- url     : https://prove2.me/theorems/db1e3b07-bf01-5ae2-9977-cf7e6ef382ec
-- title:
--   Twist: coord coord div Hom app
-- statement:
--   The Twist construction uses the coord coord div Hom app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L532-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L532-L538

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod
  resG_g_self resG_cocycle)
open GlobalTheory
open GlobalTheory.Twist
variable {X Y : Scheme.{0}} {F G H : X.Modules} {L M N : LB X}

theorem GlobalTheory.Twist.coord_coord_divHom_app (hL : L.IsLB) {V : X.Opens} (t : Γ(twist F N, V)) (n : N.ι)
    (l' l : L.ι) {W : X.Opens} (h : W ≤ V ⊓ (LB.div N L).U (n, l') ⊓ L.U l) (hn : W ≤ V ⊓ N.U n)
    (hl : W ≤ L.U l ⊓ L.U l') :
    resM F h (coord (coord ((divHom F N hL).app V t) (n, l')) l) =
      resG X hl (L.g l l' : Γ(X, L.U l ⊓ L.U l')) • resM F hn (coord t n) := by sorry
