-- Prove2me | Theorems.hex_51.hex_df.Thm_GlobalTheory_MaxCusp_finrank_hermSub
-- name    : GlobalTheory.MaxCusp.finrank_hermSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:55:41.279301+00:00
-- url     : https://prove2.me/theorems/51df6587-563e-596d-88ba-239b17be2533
-- title:
--   Max Cusp: finrank herm Sub
-- statement:
--   The Max Cusp construction uses the finrank herm Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L36-L39

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable (ι : Type) (d : ℕ)

theorem GlobalTheory.MaxCusp.finrank_hermSub [Fintype ι] : finrank ℝ (hermSub ι d) = d * d * Fintype.card ι := by sorry
