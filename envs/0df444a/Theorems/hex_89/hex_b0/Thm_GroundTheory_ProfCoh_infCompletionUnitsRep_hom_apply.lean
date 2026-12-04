-- Prove2me | Theorems.hex_89.hex_b0.Thm_GroundTheory_ProfCoh_infCompletionUnitsRep_hom_apply
-- name    : GroundTheory.ProfCoh.infCompletionUnitsRep_hom_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:38:48.724669+00:00
-- url     : https://prove2.me/theorems/89b0ed90-2f52-5025-a37e-155de6b25be3
-- title:
--   Prof Coh: inf Completion Units Rep hom apply
-- statement:
--   The Prof Coh construction uses the inf Completion Units Rep hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LocalTransition.lean#L171-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LocalTransition.lean#L171-L176

import Mathlib
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange FiniteSubfield IdeleLimit SemiLocal
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
variable {v : InfinitePlace K.1} (w : v.placesOver F.1) (w' : v.placesOver E.1) [hw : w'.1.LiesOver w.1]

theorem GroundTheory.ProfCoh.infCompletionUnitsRep_hom_apply (a : Additive (w.1.Completion)ˣ) :
    ((Additive.toMul (α := (w'.1.Completion)ˣ) ((infCompletionUnitsRep (w := w) (w' := w')).hom a) :
      (w'.1.Completion)ˣ) : w'.1.Completion) =
      NumberField.LiesOver.completionMap (v := w.1) (w := w'.1)
        (Additive.toMul (α := (w.1.Completion)ˣ) a : w.1.Completion) := by sorry

attribute [defeq] GroundTheory.ProfCoh.infCompletionUnitsRep_hom_apply
