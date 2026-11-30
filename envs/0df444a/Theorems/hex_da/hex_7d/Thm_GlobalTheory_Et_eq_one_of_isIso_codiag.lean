-- Prove2me | Theorems.hex_da.hex_7d.Thm_GlobalTheory_Et_eq_one_of_isIso_codiag
-- name    : GlobalTheory.Et.eq_one_of_isIso_codiag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:55:03.243102+00:00
-- url     : https://prove2.me/theorems/da7daaa1-6207-5010-9e3b-d4c5f36ba2f4
-- title:
--   Et: eq one of is Iso codiag
-- statement:
--   The Et construction uses the eq one of is Iso codiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsStrictlySemistableModel.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsStrictlySemistableModel.lean#L15-L31

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_95.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubsingletonObjOfIsEmpty
import Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.Et.eq_one_of_isIso_codiag {S : Scheme.{0}} (pt : S) {m : ℕ}
    (h : IsIso (Sigma.desc (fun _ : Fin m => 𝟙 S) : ∐ (fun _ : Fin m => S) ⟶ S)) : m = 1 := by sorry
