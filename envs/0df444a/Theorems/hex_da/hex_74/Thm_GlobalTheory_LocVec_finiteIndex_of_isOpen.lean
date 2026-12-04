-- Prove2me | Theorems.hex_da.hex_74.Thm_GlobalTheory_LocVec_finiteIndex_of_isOpen
-- name    : GlobalTheory.LocVec.finiteIndex_of_isOpen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:31:10.734003+00:00
-- url     : https://prove2.me/theorems/da7418d0-ad7b-5604-a90c-95f6cc9d7fef
-- title:
--   Loc Vec: finite Index of is Open
-- statement:
--   The Loc Vec construction uses the finite Index of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponentEigenvectorAtSplitPlaceIsoty.lean#L83-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponentEigenvectorAtSplitPlaceIsoty.lean#L83-L117

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_74.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsotypicPartSpannedBySplitPlaceLocalComponentStatement
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorAtSplitPlaceIsoty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocVec
open scoped BigOperators

theorem GlobalTheory.LocVec.finiteIndex_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) {C : Set G} (hC : IsCompact C) (hKC : (K : Set G) ⊆ C) (H : Subgroup K)
    (hH : IsOpen (H : Set K)) : H.FiniteIndex := by sorry
