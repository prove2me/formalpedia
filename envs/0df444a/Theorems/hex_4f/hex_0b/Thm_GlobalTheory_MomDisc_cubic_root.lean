-- Prove2me | Theorems.hex_4f.hex_0b.Thm_GlobalTheory_MomDisc_cubic_root
-- name    : GlobalTheory.MomDisc.cubic_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:48:12.984419+00:00
-- url     : https://prove2.me/theorems/4f0b9928-f721-507c-8d29-b1b4508e58b4
-- title:
--   Mom Disc: cubic root
-- statement:
--   The Mom Disc construction uses the cubic root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L17-L20

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc

theorem GlobalTheory.MomDisc.cubic_root (P : PeriodPair) {w : ℂ} (h2 : 2 * w ∈ P.lattice) (hw : w ∉ P.lattice) :
    4 * P.weierstrassP w ^ 3 - P.g₂ * P.weierstrassP w - P.g₃ = 0 := by sorry
