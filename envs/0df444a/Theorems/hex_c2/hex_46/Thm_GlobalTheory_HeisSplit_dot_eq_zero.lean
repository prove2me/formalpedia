-- Prove2me | Theorems.hex_c2.hex_46.Thm_GlobalTheory_HeisSplit_dot_eq_zero
-- name    : GlobalTheory.HeisSplit.dot_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:44:03.539418+00:00
-- url     : https://prove2.me/theorems/c24600d4-e952-513f-840a-65ec668091cc
-- title:
--   Heis Split: dot eq zero
-- statement:
--   The Heis Split construction uses the dot eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergRhoSplitArchimedeanFinite.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergRhoSplitArchimedeanFinite.lean#L19-L21

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergRhoSplitArchimedeanFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.HeisSplit

theorem GlobalTheory.HeisSplit.dot_eq_zero {R : Type} [CommRing R] {κ : Type} [Fintype κ] (e : R) (a c : κ → R) (h : e • a = 0) :
    a ⬝ᵥ (e • c) = 0 := by sorry
