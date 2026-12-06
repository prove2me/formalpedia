-- Prove2me | Theorems.hex_c8.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_kleimanNef_field_and_fibre
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.kleimanNef_field_and_fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:27:38.259828+00:00
-- url     : https://prove2.me/theorems/c8f48f91-b60f-5481-8fd5-45429792be94
-- title:
--   Giv: kleiman Nef field and fibre
-- statement:
--   The Giv construction uses the kleiman Nef field and fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/KleimanNefCriteriaHold.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/KleimanNefCriteriaHold.lean#L14-L17

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_07.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNefF
import Definitions.hex_6a.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNef
import Definitions.hex_32.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanGenericPointSectionInputStatement
import Definitions.hex_a0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanInputNefAmpleSectionCountStatement
import Definitions.hex_aa.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanNefCriteriaHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.kleimanNef_field_and_fibre : KleimanNefIntersectionNonneg ∧ KleimanNefFStatement := by sorry
