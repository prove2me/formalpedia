-- Prove2me | Theorems.hex_6c.hex_c4.Thm_GlobalTheory_HCKTypes_skew_sub
-- name    : GlobalTheory.HCKTypes.skew_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:00:08.418545+00:00
-- url     : https://prove2.me/theorems/6cc4f4a0-9bbc-5f7e-adc9-1d83804ffacf
-- title:
--   HCKTypes: skew sub
-- statement:
--   The HCKTypes construction uses the skew sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L224-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L224-L226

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

theorem GlobalTheory.HCKTypes.skew_sub {x : Cinf E} (hx : star x = x) (i j : Fin a) :
    (Matrix.single i j x - Matrix.single j i x)ᴴ = -(Matrix.single i j x - Matrix.single j i x) := by sorry
