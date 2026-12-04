-- Prove2me | Theorems.hex_90.hex_07.Thm_GlobalTheory_BranchFormula_eq_of_fockB
-- name    : GlobalTheory.BranchFormula.eq_of_fockB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:45:54.751695+00:00
-- url     : https://prove2.me/theorems/90077c40-47f6-5efa-b25c-111d6e197813
-- title:
--   Branch Formula: eq of fock B
-- statement:
--   The Branch Formula construction uses the eq of fock B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L122-L126

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable (K : Type) [Field K] (ι : Type) {N n : ℕ} (hN : N = n + 1)
variable {K ι} [Fintype ι] [CharZero K]

theorem GlobalTheory.BranchFormula.eq_of_fockB (sg : ι → DomWeight n) {x x' : VV K sg}
    (h : ∀ y ∈ VV K sg, fockB (x : Pol K ι n) y = fockB (x' : Pol K ι n) y) : x = x' := by sorry
