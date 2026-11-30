-- Prove2me | Theorems.hex_c0.hex_cc.Thm_PositivityTheory_KB_LocalOverlapAverage_actEq_apply
-- name    : PositivityTheory.KB.LocalOverlapAverage.actEq_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:16:52.857129+00:00
-- url     : https://prove2.me/theorems/c0cca1de-5224-539c-875a-c3c1aa70cc41
-- title:
--   Local Overlap Average: act Eq apply
-- statement:
--   The Local Overlap Average construction uses the act Eq apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/MeasurableSetSimplex.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/MeasurableSetSimplex.lean#L24-L24

import Definitions.hex_59.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_OverlapG
import Definitions.hex_e9.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_LowbdSmul
import Definitions.hex_23.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_MeasurableSetSimplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.LocalOverlapAverage.actEq_apply (x : Gp L N) (h : HS L N) : actEq x h = actL x h := by sorry

attribute [defeq] PositivityTheory.KB.LocalOverlapAverage.actEq_apply
