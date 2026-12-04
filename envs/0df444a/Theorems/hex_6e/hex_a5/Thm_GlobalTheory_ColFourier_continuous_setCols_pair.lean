-- Prove2me | Theorems.hex_6e.hex_a5.Thm_GlobalTheory_ColFourier_continuous_setCols_pair
-- name    : GlobalTheory.ColFourier.continuous_setCols_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:00:51.118718+00:00
-- url     : https://prove2.me/theorems/6ea5a3c8-648d-5b65-b99c-b91cc3174959
-- title:
--   Col Fourier: continuous set Cols pair
-- statement:
--   The Col Fourier construction uses the continuous set Cols pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierMemSchwartzBruhat.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierMemSchwartzBruhat.lean#L37-L45

import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierMemSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.ColFourier
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A C : Type} [Fintype A] [DecidableEq C]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [Fintype A]

theorem GlobalTheory.ColFourier.continuous_setCols_pair (P : Finset C) :
    Continuous fun q : Matrix A C k × ((Σ _ : A, P) → k) =>
      setCols P q.1 (Matrix.of fun i j => q.2 ⟨i, j⟩) := by sorry
