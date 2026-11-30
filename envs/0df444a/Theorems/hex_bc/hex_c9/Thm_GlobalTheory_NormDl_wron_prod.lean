-- Prove2me | Theorems.hex_bc.hex_c9.Thm_GlobalTheory_NormDl_wron_prod
-- name    : GlobalTheory.NormDl.wron_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:29:38.451672+00:00
-- url     : https://prove2.me/theorems/bcc9cec5-8ca7-5e1e-b59b-86de16abce73
-- title:
--   Norm Dl: wron prod
-- statement:
--   The Norm Dl construction uses the wron prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowHeckeNorm.lean#L114-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowHeckeNorm.lean#L114-L130

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
omit [IsAlgClosed Ω]

theorem GlobalTheory.NormDl.wron_prod (k : ℕ) {U V : ℕ → HahnSeries ℚ Ω} (hU : ∀ i, U i ≠ 0) (hV : ∀ i, V i ≠ 0) :
    theta 1 (∏ i ∈ Finset.range k, U i) * ∏ i ∈ Finset.range k, V i -
      (∏ i ∈ Finset.range k, U i) * theta 1 (∏ i ∈ Finset.range k, V i) =
    (∏ i ∈ Finset.range k, U i) * (∏ i ∈ Finset.range k, V i) *
      ∑ i ∈ Finset.range k, (theta 1 (U i) * V i - U i * theta 1 (V i)) / (U i * V i) := by sorry
