-- Prove2me | Theorems.hex_a4.hex_a7.Thm_GroundTheory_LocalField_repr_twistFrob_iterate
-- name    : GroundTheory.LocalField.repr_twistFrob_iterate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:53:27.746187+00:00
-- url     : https://prove2.me/theorems/a4a79edf-2c06-5e89-a19e-f55578ea9532
-- title:
--   Local Field: repr twist Frob iterate
-- statement:
--   The Local Field construction uses the repr twist Frob iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L292-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L292-L302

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

theorem GroundTheory.LocalField.repr_twistFrob_iterate {N : ℕ} (hN : (twistFrob hπ hunr m φ u)^[N] (AdjoinRoot.root (ltEisB π B m)) =
      AdjoinRoot.root (ltEisB π B m))
    (z : AdjoinRoot (ltEisB π B m)) (i : Fin (AdjoinRoot.powerBasis' (monic_ltEisB π B m)).dim) :
    (AdjoinRoot.powerBasis' (monic_ltEisB π B m)).basis.repr
        ((twistFrob hπ hunr m φ u)^[N] z) i =
      (⇑φ)^[N] ((AdjoinRoot.powerBasis' (monic_ltEisB π B m)).basis.repr z i) := by sorry
