-- Prove2me | Theorems.hex_a9.hex_1f.Thm_GlobalTheory_PairFourier_eisFourier
-- name    : GlobalTheory.PairFourier.eisFourier
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:34:37.221864+00:00
-- url     : https://prove2.me/theorems/a91fc8cd-48f8-53a5-814a-3322802cdbc9
-- title:
--   Pair Fourier: eis Fourier
-- statement:
--   The Pair Fourier construction uses the eis Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumNatCastEq.lean#L93-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumNatCastEq.lean#L93-L149

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_5b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumNatCastEq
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
open NumberField
open scoped nonZeroDivisors
open GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.PairFourier
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]

theorem GlobalTheory.PairFourier.eisFourier : EisFourier := by sorry
