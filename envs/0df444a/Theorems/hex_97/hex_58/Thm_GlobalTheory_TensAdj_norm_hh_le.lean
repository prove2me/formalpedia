-- Prove2me | Theorems.hex_97.hex_58.Thm_GlobalTheory_TensAdj_norm_hh_le
-- name    : GlobalTheory.TensAdj.norm_hh_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:07:33.618344+00:00
-- url     : https://prove2.me/theorems/97580bbc-4722-4165-9d7d-247c2653fdb8
-- title:
--   Tens Adj: norm hh le
-- statement:
--   The Tens Adj construction uses the norm hh le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrepDiscreteSeriesSum.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrepDiscreteSeriesSum.lean#L62-L73

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_19.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.TensAdj
variable {k r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.TensAdj.norm_hh_le {Γ : Matrix ι ι ℂ} (h : Γᴴ * Γ = 1) (R : Rep k r) (x : ι → R.H) :
    ‖hh Γ R x x‖ ≤ ∑ c, ‖x c‖ ^ 2 := by sorry
