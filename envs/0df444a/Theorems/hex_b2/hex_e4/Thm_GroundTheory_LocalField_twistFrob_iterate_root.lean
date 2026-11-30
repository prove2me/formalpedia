-- Prove2me | Theorems.hex_b2.hex_e4.Thm_GroundTheory_LocalField_twistFrob_iterate_root
-- name    : GroundTheory.LocalField.twistFrob_iterate_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:53:27.425917+00:00
-- url     : https://prove2.me/theorems/b2e4b282-1a57-5bcd-b111-3a2d87721430
-- title:
--   Local Field: twist Frob iterate root
-- statement:
--   The Local Field construction uses the twist Frob iterate root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L278-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L278-L284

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
  [IsAdicComplete (maximalIdeal B) B]
  (hunr : (maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] B) = maximalIdeal B) (m : ℕ)
include hπ hunr
variable (φ : B →ₐ[𝒪[K]] B) (u : 𝒪[K]ˣ)

theorem GroundTheory.LocalField.twistFrob_iterate_root (k : ℕ) :
    (twistFrob hπ hunr m φ u)^[k] (AdjoinRoot.root (ltEisB π B m)) = rootEval (isDistinguishedAt_ltEisB hπ hunr m) (ltSeries hπ B (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ k)) := by sorry
