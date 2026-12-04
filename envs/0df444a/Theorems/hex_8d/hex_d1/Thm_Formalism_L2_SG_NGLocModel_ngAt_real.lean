-- Prove2me | Theorems.hex_8d.hex_d1.Thm_Formalism_L2_SG_NGLocModel_ngAt_real
-- name    : Formalism.L2.SG.NGLocModel.ngAt_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:05:11.528468+00:00
-- url     : https://prove2.me/theorems/8dd11d0a-6e29-512d-a89c-3d474e45681f
-- title:
--   NGLoc Model: ng At real
-- statement:
--   The NGLoc Model construction uses the ng At real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGLocModel.lean#L48-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGLocModel.lean#L48-L72

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGLocModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocNG Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}

theorem Formalism.L2.SG.NGLocModel.ngAt_real (k C1 : ℕ) (hk : 2 * r + 5 ≤ k) {P : FPair H r} (hNG : NGAt k P (C1 : ℝ)) (R : Reps P)
    (d0 : Datum P) (Ds : Finset (Datum P)) (hD : ∀ d ∈ Ds, d ∈ R.RD) (hn : nn R d0 ≠ ⊤) (hHp : 0 ≤ P.Hp) :
    ∑ d ∈ Ds, Datum.wt d0 d * ‖amp R d (BBne (H := H))‖ ^ 2 ≤
        P.Hp ^ (C1 * (r + 1) ^ 2) * (((qF F : ℕ) : ℝ) ^ (k - 2 * r - 5))⁻¹ * (nn R d0).toReal ∧
      ∑ d ∈ Ds, Datum.wt d0 d * ‖amp R d (fun t => ¬ BBne (H := H) t)‖ ^ 2 ≤
        P.Hp ^ (C1 * (r + 1) ^ 2) * (nn R d0).toReal := by sorry
