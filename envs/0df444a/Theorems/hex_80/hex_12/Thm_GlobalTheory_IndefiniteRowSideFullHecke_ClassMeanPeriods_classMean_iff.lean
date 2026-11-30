-- Prove2me | Theorems.hex_80.hex_12.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassMeanPeriods_classMean_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ClassMeanPeriods.classMean_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:06.647152+00:00
-- url     : https://prove2.me/theorems/80124054-e34a-5fff-b9cc-91c634db51b1
-- title:
--   Class Mean Periods: class Mean iff
-- statement:
--   The Class Mean Periods construction uses the class Mean iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ClassMeanPeriods.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ClassMeanPeriods.lean#L38-L41

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassMeanPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ClassMeanPeriods
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open scoped nonZeroDivisors

theorem GlobalTheory.IndefiniteRowSideFullHecke.ClassMeanPeriods.classMean_iff : ClassMean ↔ ∀ D : D7, ClassMeanAt D := by sorry
