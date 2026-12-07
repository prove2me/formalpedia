-- Prove2me | Theorems.hex_52.hex_72.Thm_GlobalTheory_AdelicLimit_tendsto_entry
-- name    : GlobalTheory.AdelicLimit.tendsto_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:00:27.508127+00:00
-- url     : https://prove2.me/theorems/5272b206-9117-5597-9df0-e68e4f7f887a
-- title:
--   Adelic Limit: tendsto entry
-- statement:
--   The Adelic Limit construction uses the tendsto entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoUnitaryAdelicPointsAgreeOnGrowingFinset.lean#L88-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoUnitaryAdelicPointsAgreeOnGrowingFinset.lean#L88-L115

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_39.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AdelicLimit
variable {D : D7}
set_option maxHeartbeats 800000

theorem GlobalTheory.AdelicLimit.tendsto_entry (a : Finset (Pl D) → AE D) (b c : AE D) (hinf : ∀ T, infPart D (a T) = infPart D b)
    (hin : ∀ T, ∀ w ∈ T, compAt D w (a T) = compAt D w b)
    (hout : ∀ T w, w ∉ T → compAt D w (a T) = compAt D w c) : Tendsto a atTop (𝓝 b) := by sorry
