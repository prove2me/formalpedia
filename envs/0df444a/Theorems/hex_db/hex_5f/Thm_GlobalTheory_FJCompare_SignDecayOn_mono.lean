-- Prove2me | Theorems.hex_db.hex_5f.Thm_GlobalTheory_FJCompare_SignDecayOn_mono
-- name    : GlobalTheory.FJCompare.SignDecayOn.mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:43:40.291879+00:00
-- url     : https://prove2.me/theorems/db5f5765-d8b9-5d7f-84ab-2c4a23a427a5
-- title:
--   Sign Decay On: mono
-- statement:
--   The Sign Decay On construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SqLeQyOfLeFirstMinimum.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SqLeQyOfLeFirstMinimum.lean#L31-L32

import Mathlib
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_ba.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SublatticeCoefficients
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_94.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallyComparable
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_86.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_RealPointModes
import Definitions.hex_20.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SqLeQyOfLeFirstMinimum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FJCompare
open NumberField Complex MeasureTheory ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.RealPointModes
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.FJCompare.SignDecayOn.mono {S T : Set ℝ} (h : SignDecayOn T E) (hST : S ⊆ T) : SignDecayOn S E := by sorry
