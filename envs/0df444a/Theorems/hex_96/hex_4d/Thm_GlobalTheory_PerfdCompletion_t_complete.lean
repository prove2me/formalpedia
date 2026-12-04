-- Prove2me | Theorems.hex_96.hex_4d.Thm_GlobalTheory_PerfdCompletion_t_complete
-- name    : GlobalTheory.PerfdCompletion.t_complete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:57.073477+00:00
-- url     : https://prove2.me/theorems/964d7444-1f0f-522d-b8f0-2eac529b6f38
-- title:
--   Perfd Completion: t complete
-- statement:
--   The Perfd Completion construction uses the t complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCycPerfd.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCycPerfd.lean#L20-L26

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOne
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEqStatement
import Definitions.hex_a0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletionStatement
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidTowerSurjectiveStatement
import Definitions.hex_81.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPowStatement
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguishedStatement
import Definitions.hex_13.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePowStatement
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Ideal WittVector
open GlobalTheory GlobalTheory.PerfdCompletion

theorem GlobalTheory.PerfdCompletion.t_complete (p : ℕ) (A : Type) [CommRing A] :
    IsAdicComplete (span {(p : AdicCompletion (span {(p : A)}) A)})
      (AdicCompletion (span {(p : A)}) A) := by sorry
