-- Prove2me | Theorems.hex_5d.hex_05.Thm_GlobalTheory_Col_levEquiv_root
-- name    : GlobalTheory.Col.levEquiv_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:38:06.782257+00:00
-- url     : https://prove2.me/theorems/5d05901b-1d9b-55f4-b3ad-4673175c760c
-- title:
--   Col: lev Equiv root
-- statement:
--   The Col construction uses the lev Equiv root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsColemanLevelRingBasisOneAddXPow.lean#L52-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsColemanLevelRingBasisOneAddXPow.lean#L52-L70

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_5d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsColemanLevelRingBasisOneAddXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col
variable {R : Type} [CommRing R]

theorem GlobalTheory.Col.levEquiv_root (p m : ℕ) [hp : Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R] :
    levEquiv p m (AdjoinRoot.root (Polynomial.cyclotomic (p ^ m) R)) = ev R p m (1 + X) := by sorry
