-- Prove2me | Theorems.hex_8d.hex_a5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MomentCombSplitting_IntMomCombSplit_intMomSplit
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.IntMomCombSplit.intMomSplit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:56.763132+00:00
-- url     : https://prove2.me/theorems/8da50c4b-9611-451d-a878-de7f6207886d
-- title:
--   Int Mom Comb Split: int Mom Split
-- statement:
--   The Int Mom Comb Split construction uses the int Mom Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L109-L113

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting

theorem GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.IntMomCombSplit.intMomSplit (h : IntMomCombSplit) : IntMomSplit := by sorry
