-- Prove2me | Theorems.hex_96.hex_38.Thm_GlobalTheory_LocGL_ProjLine_Stable_ballFn_mem
-- name    : GlobalTheory.LocGL.ProjLine.Stable.ballFn_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:32:51.31545+00:00
-- url     : https://prove2.me/theorems/96382adc-f24a-558f-bb52-44fa4287bfbc
-- title:
--   Stable: ball Fn mem
-- statement:
--   The Stable construction uses the ball Fn mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqSumBallFn.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqSumBallFn.lean#L31-L39

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel OnePoint
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.LocGL.ProjLine.Stable.ballFn_mem {S : Submodule ℂ (OnePoint k → ℂ)} (hS : Stable S) {a r : k} (hr : r ≠ 0)
    (h : ballFn a r ∈ S) (b : k) {s : k} (hs : s ≠ 0) : ballFn b s ∈ S := by sorry
