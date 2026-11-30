-- Prove2me | Theorems.hex_b5.hex_2d.Thm_GlobalTheory_Cusp_isGreatest_wittIndex
-- name    : GlobalTheory.Cusp.isGreatest_wittIndex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:14:27.292559+00:00
-- url     : https://prove2.me/theorems/b52db4b7-1b41-5416-9ab3-6ca79070fb87
-- title:
--   Cusp: is Greatest witt Index
-- statement:
--   The Cusp construction uses the is Greatest witt Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L602-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L602-L606

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (V : HSpace E)

theorem GlobalTheory.Cusp.isGreatest_wittIndex :
    IsGreatest {d | ∃ W : Submodule E V.V, W ≤ perp V W ∧ Module.finrank E W = d} (wittIndex V) := by sorry
