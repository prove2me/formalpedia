-- Prove2me | Theorems.hex_83.hex_1a.Thm_GlobalTheory_LoopC_CovTerm_num
-- name    : GlobalTheory.LoopC.CovTerm.num
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:35:36.974646+00:00
-- url     : https://prove2.me/theorems/831ab4fe-165e-52fd-9edf-94a0f9435987
-- title:
--   Cov Term: num
-- statement:
--   The Cov Term construction uses the num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralUnipotentStabilizerOfTerm.lean#L345-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralUnipotentStabilizerOfTerm.lean#L345-L393

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_81.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometryStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.CovTerm

theorem GlobalTheory.LoopC.CovTerm.num (b rd ρ d P S NI : ℝ) (N f r c n : ℕ) (hb : 2 ≤ b) (hN : N = r + 1) (hr : 1 ≤ r)
    (hn : n = c + 20) (hrd0 : 0 ≤ rd) (hrd : rd ≤ b) (hd0 : 0 ≤ d) (hd : d ≤ b ^ f) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ b ^ (2 * N)) (hNI0 : 0 ≤ NI) (hNI : NI ≤ (b ^ ((1 + 4 * c) * N)) ^ (4 * f) * P ^ 10)
    (hP0 : 0 ≤ P) (hP : P ≤ (b ^ ((2 + 4 * n) * N ^ 2)) ^ (N * f) * S) (hS : 1 ≤ S) :
    (d * (4 * (N : ℝ) ^ 2) ^ f * ((4 ^ N * (N.factorial : ℝ) ^ 2 * ρ ^ (2 * N)) ^ f * P ^ 2) ^ 4 * NI *
        (N.factorial : ℝ) ^ (2 * f)) ^ (N ^ 2) * rd ^ (2 * f * N ^ 3) ≤
      ((b ^ (n * (2 * N) ^ 2 * f)) ^ (n * (2 * N)) * S ^ 4) ^ (n * r ^ 2) := by sorry
