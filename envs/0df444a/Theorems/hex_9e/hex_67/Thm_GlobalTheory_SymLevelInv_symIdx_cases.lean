-- Prove2me | Theorems.hex_9e.hex_67.Thm_GlobalTheory_SymLevelInv_symIdx_cases
-- name    : GlobalTheory.SymLevelInv.symIdx_cases
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:17:16.552399+00:00
-- url     : https://prove2.me/theorems/9e67a502-7c07-506a-9473-fe7c068966ac
-- title:
--   Sym Level Inv: sym Idx cases
-- statement:
--   The Sym Level Inv construction uses the sym Idx cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L84-L86

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {κ : Type} [CommRing κ]

theorem GlobalTheory.SymLevelInv.symIdx_cases (k rS i : ℕ) : (i < k ∧ symIdx k rS i = i + rS) ∨
    (k ≤ i ∧ i < k + rS ∧ symIdx k rS i = i - k) ∨ (k + rS ≤ i ∧ symIdx k rS i = i) := by sorry
