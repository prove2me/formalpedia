-- Prove2me | Theorems.hex_88.hex_4b.Thm_GlobalTheory_SignedBlockCount_minor_self_ne
-- name    : GlobalTheory.SignedBlockCount.minor_self_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:01:15.285142+00:00
-- url     : https://prove2.me/theorems/884b28f6-a116-57e0-8958-1c00cffbc547
-- title:
--   Signed Block Count: minor self ne
-- statement:
--   The Signed Block Count construction uses the minor self ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignedBlockAntidiagWithLeadingMinorsEncardLe.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignedBlockAntidiagWithLeadingMinorsEncardLe.lean#L58-L60

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedBlockAntidiagWithLeadingMinorsEncardLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.SignedBlockCount
open Formalism.MainNotions.S.Loc
variable {K : Type} [Field K]

theorem GlobalTheory.SignedBlockCount.minor_self_ne (t : Kˣ) (s : ℕ+) (bs : List (Kˣ × ℕ+)) : minor ((t, s) :: bs) s ≠ 0 := by sorry
