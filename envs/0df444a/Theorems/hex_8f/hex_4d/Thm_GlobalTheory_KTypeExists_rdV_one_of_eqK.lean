-- Prove2me | Theorems.hex_8f.hex_4d.Thm_GlobalTheory_KTypeExists_rdV_one_of_eqK
-- name    : GlobalTheory.KTypeExists.rdV_one_of_eqK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:59.067249+00:00
-- url     : https://prove2.me/theorems/8f4de1bc-02bd-509e-b85c-89879d9f0b2a
-- title:
--   KType Exists: rd V one of eq K
-- statement:
--   The KType Exists construction uses the rd V one of eq K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L197-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L197-L204

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
variable {n : ℕ} {ε : Fin n → Bool} {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
  {F : Matrix (Fin n) (Fin n) ℂ → B}

theorem GlobalTheory.KTypeExists.rdV_one_of_eqK (hs : SmoothOnGV ε F) {f : Matrix (Fin n) (Fin n) ℂ → B} {b : B}
    (hf : ∀ g ∈ Kset ε, f g = F g * b) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X) :
    RdV X f 1 = RdV X F 1 * b := by sorry
