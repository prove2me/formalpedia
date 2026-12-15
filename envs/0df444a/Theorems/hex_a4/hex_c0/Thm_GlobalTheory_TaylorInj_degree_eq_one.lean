-- Prove2me | Theorems.hex_a4.hex_c0.Thm_GlobalTheory_TaylorInj_degree_eq_one
-- name    : GlobalTheory.TaylorInj.degree_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:38:53.376228+00:00
-- url     : https://prove2.me/theorems/a4c001ec-1155-56af-a010-fa391737e362
-- title:
--   Taylor Inj: degree eq one
-- statement:
--   The Taylor Inj construction uses the degree eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L34-L53

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj

theorem GlobalTheory.TaylorInj.degree_eq_one {n : ℕ} {D : Fin n →₀ ℕ} (h : D.degree = 1) : ∃ s, D = Finsupp.single s 1 := by sorry
