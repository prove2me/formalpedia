-- Prove2me | Theorems.hex_ca.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_rank_formula
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rank_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:36.062153+00:00
-- url     : https://prove2.me/theorems/ca3861b6-9929-5966-a9cc-5a27001c3474
-- title:
--   Local Lattice Bases: ramified rank formula
-- statement:
--   The Local Lattice Bases construction uses the ramified rank formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L122-L134

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_44.hex_5f.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_MulSingleMulApplySelf
import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rank_formula (D : D7) (u : D.what₂.Word) (M : FreeRankModel (D.mem u).A) (hS : Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u) :
    ((D.mem u).A.du : ℚ) = (D.duS u : ℚ) * (1 - 1 / (((D.mem u).A.T : ℚ) - 1)) ^ D.R.f := by sorry
