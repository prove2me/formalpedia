-- Prove2me | Theorems.hex_6e.hex_9f.Thm_GlobalTheory_SheafCycle_dim_add_one_le
-- name    : GlobalTheory.SheafCycle.dim_add_one_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:46:30.42703+00:00
-- url     : https://prove2.me/theorems/6e9faa62-bd9c-5d9c-8a77-1d3eb35e75f6
-- title:
--   Sheaf Cycle: dim add one le
-- statement:
--   The Sheaf Cycle construction uses the dim add one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberSheafEqSumLengthMulCycle.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberSheafEqSumLengthMulCycle.lean#L24-L27

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportPushforwardSubsetImageOfIsClosedImmersion
import Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIntersectionNumberEqGenericRankMulStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimAddOneLeOfSsubsetStatement
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthStalkNeTopOfNoGenerisationStatement
import Definitions.hex_9a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthStalkReducedClosedGenericPointEqRankStatement
import Definitions.hex_e2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberSheafEqSumLengthMulCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SheafCycle

theorem GlobalTheory.SheafCycle.dim_add_one_le {T : Type} [TopologicalSpace T] {A B : Set T} (hA : IsClosed A)
    (hAi : IsIrreducible A) (hBi : IsIrreducible B) (h : A ⊂ B) :
    topologicalKrullDim A + 1 ≤ topologicalKrullDim B := by sorry
