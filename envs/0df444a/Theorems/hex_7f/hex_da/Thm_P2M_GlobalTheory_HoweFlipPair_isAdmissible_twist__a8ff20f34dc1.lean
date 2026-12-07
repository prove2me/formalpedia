-- Prove2me | Theorems.hex_7f.hex_da.Thm_P2M_GlobalTheory_HoweFlipPair_isAdmissible_twist__a8ff20f34dc1
-- name    : P2M_GlobalTheory_HoweFlipPair_isAdmissible_twist__a8ff20f34dc1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:00:17.349228+00:00
-- url     : https://prove2.me/theorems/7fda68e1-e7ce-5118-bed9-cc40f9bf3411
-- title:
--   P2 M Global Theory Howe Flip Pair is Admissible twist  a8ff20f34dc1: P2 M Global Theory Howe Flip Pair is Admissible twist  a8ff20f34dc1
-- statement:
--   The P2 M Global Theory Howe Flip Pair is Admissible twist  a8ff20f34dc1 construction uses the P2 M Global Theory Howe Flip Pair is Admissible twist  a8ff20f34dc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothUnitaryHomSpaceDimension.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothUnitaryHomSpaceDimension.lean#L68-L81

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguezStatement
import Definitions.hex_39.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairContragredientQuotientStatement
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexiveStatement
import Definitions.hex_4e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaCorrespondenceLargeRank
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_be.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimension
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.SplitFlip Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweFlipPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_HoweFlipPair_isAdmissible_twist__a8ff20f34dc1 {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {χ : G →* ℂˣ} (hπ : IsAdmissible π)
    (hχ : IsSmoothChar χ) : IsAdmissible (twist π χ) := by sorry

alias «GlobalTheory».«HoweFlipPair».«isAdmissible_twist'» := P2M_GlobalTheory_HoweFlipPair_isAdmissible_twist__a8ff20f34dc1
