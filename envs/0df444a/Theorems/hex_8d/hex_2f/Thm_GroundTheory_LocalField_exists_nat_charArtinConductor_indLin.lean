-- Prove2me | Theorems.hex_8d.hex_2f.Thm_GroundTheory_LocalField_exists_nat_charArtinConductor_indLin
-- name    : GroundTheory.LocalField.exists_nat_charArtinConductor_indLin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:22.545371+00:00
-- url     : https://prove2.me/theorems/8d2f0676-ecff-540e-8e26-61abc5f8805e
-- title:
--   Local Field: exists nat char Artin Conductor ind Lin
-- statement:
--   The Local Field construction uses the exists nat char Artin Conductor ind Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L50-L64

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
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
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]

theorem GroundTheory.LocalField.exists_nat_charArtinConductor_indLin (H : Subgroup (L ≃ₐ[K] L)) (l : H →* ℂˣ) :
    ∃ n : ℕ, charArtinConductor K L (indLin H l) = n := by sorry
