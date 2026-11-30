-- Prove2me | Theorems.hex_64.hex_76.Thm_GlobalTheory_NModHigh_card_roots
-- name    : GlobalTheory.NModHigh.card_roots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:35:32.946312+00:00
-- url     : https://prove2.me/theorems/64767b83-6e30-4a81-96da-022eb58d5894
-- title:
--   NMod High: card roots
-- statement:
--   The NMod High construction uses the card roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L378-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L378-L381

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_300
omit [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [TameDescentExponentData K l e a]

theorem GlobalTheory.NModHigh.card_roots (l a : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [TameDescentExponentData K l e a] :
    Nat.card (rootsOfUnity e K) = e := by sorry
