-- Prove2me | Theorems.hex_b1.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2b_boxCountAll_iff
-- name    : Formalism.L2.GlobalTheoryTheory.MergeGL2b.boxCountAll_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:05:04.148827+00:00
-- url     : https://prove2.me/theorems/b103561f-1784-5056-852f-8dcc32a109a0
-- title:
--   Merge GL2b: box Count All iff
-- statement:
--   The Merge GL2b construction uses the box Count All iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/AnalyticConclusionCompatibleMeanSquare.lean#L52-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/AnalyticConclusionCompatibleMeanSquare.lean#L52-L52

import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Definitions.hex_5b.hex_a8.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountAllStatement
import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareOfPrimeNumberTheorem
import Definitions.hex_88.hex_6c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareWeakOfPrimeNumberTheorem
import Definitions.hex_4f.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.MergeGL2b
open Formalism.LFunctionChainParameters Formalism.HermitianLattices Formalism.L2.GlobalTheoryTheory.MergeGL2

theorem Formalism.L2.GlobalTheoryTheory.MergeGL2b.boxCountAll_iff : BoxCountUnconditional.BoxCountAll ↔ ∃ C : ℝ, ZeroFreeRegionGL2.BoxCountHyp C := by sorry
