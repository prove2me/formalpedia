-- Prove2me | Theorems.hex_49.hex_f0.Thm_GlobalTheory_etale_adjoinRoot_of_isUnit_derivative
-- name    : GlobalTheory.etale_adjoinRoot_of_isUnit_derivative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:19:45.281762+00:00
-- url     : https://prove2.me/theorems/49f0b42a-3522-4233-9709-68ef2b095af2
-- title:
--   Global Theory: etale adjoin Root of is Unit derivative
-- statement:
--   The Global Theory construction uses the etale adjoin Root of is Unit derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEquivalenceFiniteEtaleBaseChangeResidueField.lean#L97-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEquivalenceFiniteEtaleBaseChangeResidueField.lean#L97-L111

import Mathlib
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing Polynomial TensorProduct

theorem GlobalTheory.etale_adjoinRoot_of_isUnit_derivative {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic)
    (h : IsUnit (AdjoinRoot.mk f f.derivative)) : Algebra.Etale R (AdjoinRoot f) := by sorry
