-- Prove2me | Theorems.hex_9a.hex_7c.Thm_GlobalTheory_Twist_coord_twistTwistIso_hom_app
-- name    : GlobalTheory.Twist.coord_twistTwistIso_hom_app
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:09:03.490177+00:00
-- url     : https://prove2.me/theorems/9a7c0e7f-a2b9-4024-b44f-59a26fa963a6
-- title:
--   Twist: coord twist Twist Iso hom app
-- statement:
--   The Twist construction uses the coord twist Twist Iso hom app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L776-L792
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L776-L792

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

theorem GlobalTheory.Twist.coord_twistTwistIso_hom_app (hL : L.IsLB) (hM : M.IsLB) (hN : N.IsLB)
    (w : LB.Gen (LB.div (LB.div N L) M)) (hw : w.IsGen) {V : X.Opens}
    (s : Γ(twist (twist F L) M, V)) (n : N.ι) (l : L.ι) (m : M.ι) {W : X.Opens}
    (hn : W ≤ V ⊓ N.U n) (hm : W ≤ V ⊓ M.U m ⊓ L.U l) (h : W ≤ N.U n ⊓ L.U l ⊓ M.U m) :
    resM F hn (coord ((twistTwistIso F hL hM hN w hw).hom.app V s) n) =
      resG X h (tripleUnit w n l m : Γ(X, N.U n ⊓ L.U l ⊓ M.U m)) •
        resM F hm (coord (coord s m) l) := by sorry
