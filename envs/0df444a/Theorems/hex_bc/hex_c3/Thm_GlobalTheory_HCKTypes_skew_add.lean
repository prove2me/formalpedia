-- Prove2me | Theorems.hex_bc.hex_c3.Thm_GlobalTheory_HCKTypes_skew_add
-- name    : GlobalTheory.HCKTypes.skew_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:00:47.746591+00:00
-- url     : https://prove2.me/theorems/bcc311b9-4875-56c5-8bb7-1da250801f9f
-- title:
--   HCKTypes: skew add
-- statement:
--   The HCKTypes construction uses the skew add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L229-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L229-L234

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.HCKTypes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (W : Submodule ℂ (Kinf E a → ℂ))
variable {W}
open scoped Matrix
omit [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.HCKTypes.skew_add {y : Cinf E} (hy : star y = -y) (i j : Fin a) :
    (Matrix.single i j y + Matrix.single j i y)ᴴ = -(Matrix.single i j y + Matrix.single j i y) := by sorry
