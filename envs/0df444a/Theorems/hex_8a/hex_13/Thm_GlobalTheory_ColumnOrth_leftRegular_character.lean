-- Prove2me | Theorems.hex_8a.hex_13.Thm_GlobalTheory_ColumnOrth_leftRegular_character
-- name    : GlobalTheory.ColumnOrth.leftRegular_character
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:28:45.598902+00:00
-- url     : https://prove2.me/theorems/8a13d8be-6f56-494e-bbd9-90781e812cb7
-- title:
--   Column Orth: left Regular character
-- statement:
--   The Column Orth construction uses the left Regular character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumIrrCharOneMulIrrCharColumnOrthogonality.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumIrrCharOneMulIrrCharColumnOrthogonality.lean#L11-L22

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
import Definitions.hex_bf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
open GlobalTheory GlobalTheory.ColumnOrth
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem GlobalTheory.ColumnOrth.leftRegular_character (g : G) :
    (Representation.leftRegular ℂ G).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by sorry
