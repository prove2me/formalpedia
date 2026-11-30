-- Prove2me | Theorems.hex_9a.hex_c7.Thm_GlobalTheory_ArcSpecialise_pmaps_psiOn
-- name    : GlobalTheory.ArcSpecialise.pmaps_psiOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:54.43433+00:00
-- url     : https://prove2.me/theorems/9ac76de2-8158-4391-bbac-e061ccf32b1b
-- title:
--   Arc Specialise: pmaps psi On
-- statement:
--   The Arc Specialise construction uses the pmaps psi On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L117-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L117-L133

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : DegPre R} {D' : DegPre R'}

theorem GlobalTheory.ArcSpecialise.pmaps_psiOn {g : R →+* R'} (hD : IsPullDeg g D D') {Wo : (Spec (CommRingCat.of R)).Opens} (ψ : PsiOn D Wo)
    {Y : Scheme.{0}} (s : Y ⟶ (TK R').left) (zo : Y ⟶ (TW Wo).left) (hz : zo ≫ Wo.ι = s ≫ jK R' ≫ specOf g)
    (x : D'.X) :
    (s ≫ D'.xK x) ≫ PsiEvenPull.proj hD = 𝟙 _ ≫ zo ≫ (toUnit (TW Wo) ≫ D.c (hD.xe x)).left ∧
    PMaps hD.w (K := PUnit) (fun _ => s ≫ D'.xK x) (fun _ => zo ≫ (toUnit (TW Wo) ≫ D.c (hD.xe x)).left)
      (fun _ => -1) (LB.pullGen _ _ _ (D'.psi x) s) (LB.pullGen _ _ _ (ψ.psi (hD.xe x)) zo) (𝟙 _) := by sorry
