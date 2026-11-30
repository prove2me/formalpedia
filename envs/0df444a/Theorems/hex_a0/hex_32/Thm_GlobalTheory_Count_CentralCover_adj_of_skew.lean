-- Prove2me | Theorems.hex_a0.hex_32.Thm_GlobalTheory_Count_CentralCover_adj_of_skew
-- name    : GlobalTheory.Count.CentralCover.adj_of_skew
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:35:31.178295+00:00
-- url     : https://prove2.me/theorems/a032f3ad-37fb-57e9-8ef5-194aa2337f33
-- title:
--   Central Cover: adj of skew
-- statement:
--   The Central Cover construction uses the adj of skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NilradicalCenterIntegralCoveringRadius.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NilradicalCenterIntegralCoveringRadius.lean#L67-L74

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvLeSizeQAboveOrthogonalSaturatedStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexSpanAtRealPlaceAutPointLatticePropertiesStatement
import Definitions.hex_04.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubquotientCoveringRadiusRealPlacesStatement
import Definitions.hex_ea.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilradicalCenterIntegralCoveringRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.CentralCover
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
local notation "h" => Formalism.UG.hform (starRingEnd K)

theorem GlobalTheory.Count.CentralCover.adj_of_skew {J Z : Matrix (Fin n) (Fin n) K} (hJ : Formalism.UG.IsHerm (starRingEnd K) J)
    (hd : J.det ≠ 0) (hZ : IsSkew (starRingEnd K) J Z) : adj J Z = -Z := by sorry
