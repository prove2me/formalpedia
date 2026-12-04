-- Prove2me | Theorems.hex_b7.hex_df.Thm_GlobalTheory_ColFourier_continuous_setCols_left
-- name    : GlobalTheory.ColFourier.continuous_setCols_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:00:50.415644+00:00
-- url     : https://prove2.me/theorems/b7df6072-b538-50f9-aa42-db47d1932916
-- title:
--   Col Fourier: continuous set Cols left
-- statement:
--   The Col Fourier construction uses the continuous set Cols left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierMemSchwartzBruhat.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierMemSchwartzBruhat.lean#L28-L34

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

theorem GlobalTheory.ColFourier.continuous_setCols_left (P : Finset C) (T : Matrix A P k) :
    Continuous fun Y : Matrix A C k => setCols P Y T := by sorry
