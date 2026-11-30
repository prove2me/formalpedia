-- Prove2me | Theorems.hex_74.hex_c3.Thm_GlobalTheory_HolExt_peak_lt
-- name    : GlobalTheory.HolExt.peak_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:01:42.816321+00:00
-- url     : https://prove2.me/theorems/74c36fad-9dc3-534f-9178-a05f1d005122
-- title:
--   Hol Ext: peak lt
-- statement:
--   The Hol Ext construction uses the peak lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HolomorphicExtensionCompactRep.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HolomorphicExtensionCompactRep.lean#L56-L67

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IntegralAgainstLinearApply
import Definitions.hex_16.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HolomorphicExtensionCompactRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
open MeasureTheory Filter Topology
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolExt

theorem GlobalTheory.HolExt.peak_lt {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ} (hg : gᴴ * g = 1) (h1 : g ≠ 1) :
    peak g < peak (1 : Matrix (Fin n) (Fin n) ℂ) := by sorry
