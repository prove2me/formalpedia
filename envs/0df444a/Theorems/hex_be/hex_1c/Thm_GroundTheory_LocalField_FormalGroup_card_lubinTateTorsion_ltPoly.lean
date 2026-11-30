-- Prove2me | Theorems.hex_be.hex_1c.Thm_GroundTheory_LocalField_FormalGroup_card_lubinTateTorsion_ltPoly
-- name    : GroundTheory.LocalField.FormalGroup.card_lubinTateTorsion_ltPoly
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:37:08.418295+00:00
-- url     : https://prove2.me/theorems/be1ceb4e-4b12-51d8-b50a-c635fab2f7f5
-- title:
--   Formal Group: card lubin Tate Torsion lt Poly
-- statement:
--   The Formal Group construction uses the card lubin Tate Torsion lt Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L358-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L358-L378

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π}
variable [IsSepClosed Ω]

theorem GroundTheory.LocalField.FormalGroup.card_lubinTateTorsion_ltPoly (n : ℕ) :
    Nat.card (lubinTateTorsion Ω (hπ := hπ) (isLubinTateSeries_ltPoly π) n) =
      Nat.card 𝓀[K] ^ n := by sorry
