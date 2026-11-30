-- Prove2me | Theorems.hex_4b.hex_b2.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_isHomogeneous_lin
-- name    : GlobalTheory.HeckeFamilyMatrices.PerCoc.isHomogeneous_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:26:20.724758+00:00
-- url     : https://prove2.me/theorems/4bb24b3b-2a7f-4745-8ee6-231e31ba2d05
-- title:
--   Per Coc: is Homogeneous lin
-- statement:
--   The Per Coc construction uses the is Homogeneous lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerPeriodCocycleMemCocyclesAndEq.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerPeriodCocycleMemCocyclesAndEq.lean#L35-L39

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.PerCoc

theorem GlobalTheory.HeckeFamilyMatrices.PerCoc.isHomogeneous_lin (a b : ℂ) :
    (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by sorry
