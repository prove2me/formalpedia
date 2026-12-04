-- Prove2me | Theorems.hex_89.hex_6f.Thm_GlobalTheory_TrDualExpand_sum_zmod_val
-- name    : GlobalTheory.TrDualExpand.sum_zmod_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:59:22.291252+00:00
-- url     : https://prove2.me/theorems/896fb043-7176-54c7-96f9-47eb4c5adf5e
-- title:
--   Tr Dual Expand: sum zmod val
-- statement:
--   The Tr Dual Expand construction uses the sum zmod val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceDualExpansionOrbitLength.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceDualExpansionOrbitLength.lean#L18-L23

import Mathlib
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.TrDualExpand
variable {K : Type} [Field K]

theorem GlobalTheory.TrDualExpand.sum_zmod_val {d : ℕ} [NeZero d] (F : ℕ → K) :
    ∑ s : ZMod d, F s.val = ∑ n ∈ Finset.range d, F n := by sorry
