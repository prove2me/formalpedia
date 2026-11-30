-- Prove2me | Theorems.hex_4f.hex_cd.Thm_GroundTheory_LocalField_FormalGroup_card_lubinTateTorsion
-- name    : GroundTheory.LocalField.FormalGroup.card_lubinTateTorsion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:46.442475+00:00
-- url     : https://prove2.me/theorems/4fcd2030-5087-5bca-a8db-59b33aa6181a
-- title:
--   Formal Group: card lubin Tate Torsion
-- statement:
--   The Formal Group construction uses the card lubin Tate Torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L390-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L390-L394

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
variable {f : PowerSeries 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.card_lubinTateTorsion (hf : IsLubinTateSeries π f) (n : ℕ) :
    Nat.card (lubinTateTorsion Ω (hπ := hπ) hf n) = Nat.card 𝓀[K] ^ n := by sorry
