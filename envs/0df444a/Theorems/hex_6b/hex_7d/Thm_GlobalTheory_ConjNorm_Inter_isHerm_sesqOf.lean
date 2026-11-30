-- Prove2me | Theorems.hex_6b.hex_7d.Thm_GlobalTheory_ConjNorm_Inter_isHerm_sesqOf
-- name    : GlobalTheory.ConjNorm.Inter.isHerm_sesqOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:35:46.24585+00:00
-- url     : https://prove2.me/theorems/6b7d556d-19f0-46ac-8fcc-75124300082f
-- title:
--   Inter: is Herm sesq Of
-- statement:
--   The Inter construction uses the is Herm sesq Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsHermSesqOf.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsHermSesqOf.lean#L34-L37

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_22.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OfDualFamilies
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyInverseHalfDifferent
import Definitions.hex_a0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyHomLattice
import Definitions.hex_2e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHermSesqOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ConjNorm GlobalTheory.ConjNorm.Inter
open GlobalTheory.ThetaInter
open Formalism.L2.Th1.H

theorem GlobalTheory.ConjNorm.Inter.isHerm_sesqOf (D : D7) (T : Tor D) (N N' : ℕ) : IsHerm (sesqOf D T N N') := by sorry
