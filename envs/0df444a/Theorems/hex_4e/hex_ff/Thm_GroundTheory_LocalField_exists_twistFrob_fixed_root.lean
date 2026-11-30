-- Prove2me | Theorems.hex_4e.hex_ff.Thm_GroundTheory_LocalField_exists_twistFrob_fixed_root
-- name    : GroundTheory.LocalField.exists_twistFrob_fixed_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:53:26.438945+00:00
-- url     : https://prove2.me/theorems/4eff38db-78eb-5e04-89cc-7fc50d33fe5b
-- title:
--   Local Field: exists twist Frob fixed root
-- statement:
--   The Local Field construction uses the exists twist Frob fixed root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L318-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L318-L349

import Mathlib
import Definitions.hex_b0.hex_6f.Def_GroundTheory_LocalFields_LubinTateReciprocity_RootEval
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]} (hπ : Irreducible π)
  {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra 𝒪[K] B]
  [IsAdicComplete (maximalIdeal B) B] [IsAlgClosed (ResidueField B)]
  (hunr : (maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] B) = maximalIdeal B) (m : ℕ)
  (φ : B →ₐ[𝒪[K]] B) (hφ : ∀ x : B, residue B (φ x) = residue B x ^ Nat.card 𝓀[K])
  (u : 𝒪[K]ˣ)
include hφ

theorem GroundTheory.LocalField.exists_twistFrob_fixed_root :
    ∃ x : AdjoinRoot (ltEisB π B m), twistFrob hπ hunr m φ u x = x ∧
      Polynomial.aeval x (ltEisB ((u : 𝒪[K]) * π) B m) = 0 := by sorry
