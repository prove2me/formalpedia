-- Prove2me | Theorems.hex_83.hex_33.Thm_Formalism_L2_Pj_QAt_qat_of_bridge
-- name    : Formalism.L2.Pj.QAt.qat_of_bridge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:29:32.613108+00:00
-- url     : https://prove2.me/theorems/833327e7-1d15-5dce-a603-cf4e04ea8f5a
-- title:
--   QAt: qat of bridge
-- statement:
--   The QAt construction uses the qat of bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/QatOfBridge.lean#L37-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/QatOfBridge.lean#L37-L70

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2b.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCorePf
import Definitions.hex_2e.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
variable {D : D7}

theorem Formalism.L2.Pj.QAt.qat_of_bridge (hL : QuotLocalStatement) (hLD : LenDescentStatement) (large₂ : SizeData₂ D)
    (B : WeightFamilies.Prov D) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Ck Ch Ah Cc Ac T c : ℝ)
    (hlat : Submodule.IsLattice B.KO (B.Mlat j ka))
    (hbr : QBridgeAt large₂ B j ka CR Ch Ah Cc Ac T c) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.QAt large₂ B j ka CR Ck Ch Ah Cc Ac T c := by sorry
