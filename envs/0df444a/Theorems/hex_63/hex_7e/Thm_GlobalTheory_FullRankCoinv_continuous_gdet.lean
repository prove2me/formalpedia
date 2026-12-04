-- Prove2me | Theorems.hex_63.hex_7e.Thm_GlobalTheory_FullRankCoinv_continuous_gdet
-- name    : GlobalTheory.FullRankCoinv.continuous_gdet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:36:48.674842+00:00
-- url     : https://prove2.me/theorems/637e2686-2582-5abe-9ca7-886edc67e3ae
-- title:
--   Full Rank Coinv: continuous gdet
-- statement:
--   The Full Rank Coinv construction uses the continuous gdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableFullRankZeta.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableFullRankZeta.lean#L23-L30

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.continuous_gdet (n : ℕ) : Continuous (gdet : GL (Fin n) k → kˣ) := by sorry
