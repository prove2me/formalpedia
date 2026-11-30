-- Prove2me | Theorems.hex_5e.hex_c9.Thm_GlobalTheory_DlUp_eOm_pow
-- name    : GlobalTheory.DlUp.eOm_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:10.00192+00:00
-- url     : https://prove2.me/theorems/5ec91099-5387-4515-9cac-36353657fd5c
-- title:
--   Dl Up: e Om pow
-- statement:
--   The Dl Up construction uses the e Om pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionUpperTriangularAction.lean#L40-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionUpperTriangularAction.lean#L40-L58

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_fe.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerExpSlashUpperTriangularEqSubstStatement
import Definitions.hex_f7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOneStatement
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesQDerivativeSubstUpperTriangularStatement
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionUpperTriangularAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.DlUp
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.DlUp.eOm_pow [IsAlgClosed Ω] (ε : Ω →+* ℂ) (x : ℚ) : eOm ε x ^ x.den = 1 := by sorry
