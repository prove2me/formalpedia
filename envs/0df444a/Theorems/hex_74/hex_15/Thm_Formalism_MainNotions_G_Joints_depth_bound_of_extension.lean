-- Prove2me | Theorems.hex_74.hex_15.Thm_Formalism_MainNotions_G_Joints_depth_bound_of_extension
-- name    : Formalism.MainNotions.G.Joints.depth_bound_of_extension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:17.316129+00:00
-- url     : https://prove2.me/theorems/7415d960-ef83-5964-b995-912de4e3178c
-- title:
--   Joints: depth bound of extension
-- statement:
--   The Joints construction uses the depth bound of extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/Joints.lean#L687-L713
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/Joints.lean#L687-L713

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.G.Joints.depth_bound_of_extension (D : Formalism.BasicNotions.D7) (C₀ CH CA CE1 CE2 Cm Ckap Ct Cc : ℝ)
    (h : Formalism.MainNotions.ColumnSystems.HerrExtensionClass D C₀ CH CH CH CH CH CE1 CE2 Cm Ckap Ct Cc)
    (hk : ∀ (X : Formalism.MainNotions.ColumnSystems.Loc) [NeZero X.m] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
      Formalism.MainNotions.ColumnSystems.HIext C₀ CH CH CH CH CH X →
      Formalism.MainNotions.ColumnSystems.DjHyp O C₀ CE1 CE2 Cm X (fun _ => depthD CA X.p X.a X.TT.card X.N1 X.m X.Y)
        (fun j => Formalism.MainNotions.G.kapT O X.p X.m (X.seg C₀ CE1 CE2 j) (X.m0 Cm) (depthD CA X.p X.a X.TT.card X.N1 X.m X.Y)
          (segATop X.TT X.aT j) (segAPlus X.TT X.aT j))) :
    admB2 D C₀ CH CA CE1 CE2 Cm Ckap Ct Cc := by sorry
