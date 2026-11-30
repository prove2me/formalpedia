-- Prove2me | Theorems.hex_59.hex_0b.Thm_GlobalTheory_GramHeight_G_inv_le
-- name    : GlobalTheory.GramHeight.G_inv_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:57.331735+00:00
-- url     : https://prove2.me/theorems/590b10a8-4dfc-58dc-954f-aa1273073a6d
-- title:
--   Gram Height: G inv le
-- statement:
--   The Gram Height construction uses the G inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L214-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L214-L307

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)

theorem GlobalTheory.GramHeight.G_inv_le (Z : GramM D) (h : ∀ a b, IsIntegral ℤ (Z a b)) (hr : 1 ≤ D.R.rS) {T T' : ℕ} (hT : 1 ≤ T)
    (hT' : 1 ≤ T') {Y : ℝ} (hY : D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) ≤ Y) :
    ∏ τ, max 1 (Gz D T T' Z τ)⁻¹ ≤ (Y ^ 2 * (2 * T * T')) ^ D.R.f * QQ D Z ^ 2 := by sorry
