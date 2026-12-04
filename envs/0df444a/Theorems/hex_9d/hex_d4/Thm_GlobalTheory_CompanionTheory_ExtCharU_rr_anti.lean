-- Prove2me | Theorems.hex_9d.hex_d4.Thm_GlobalTheory_CompanionTheory_ExtCharU_rr_anti
-- name    : GlobalTheory.CompanionTheory.ExtCharU.rr_anti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:04.898068+00:00
-- url     : https://prove2.me/theorems/9dd42482-4125-51b0-b18e-ff1dd107a2bc
-- title:
--   Ext Char U: rr anti
-- statement:
--   The Ext Char U construction uses the rr anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstEqOne.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstEqOne.lean#L36-L38

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_28.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExtCharU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ExtCharU.rr_anti (n : ℕ) : StrictAnti (rr n) := by sorry
