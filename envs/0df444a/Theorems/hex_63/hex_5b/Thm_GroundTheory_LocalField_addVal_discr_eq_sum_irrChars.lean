-- Prove2me | Theorems.hex_63.hex_5b.Thm_GroundTheory_LocalField_addVal_discr_eq_sum_irrChars
-- name    : GroundTheory.LocalField.addVal_discr_eq_sum_irrChars
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:52.810233+00:00
-- url     : https://prove2.me/theorems/635b36b5-8df5-5886-ab6c-abffb29f6adf
-- title:
--   Local Field: add Val discr eq sum irr Chars
-- statement:
--   The Local Field construction uses the add Val discr eq sum irr Chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorIrreducible.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorIrreducible.lean#L42-L47

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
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
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]

theorem GroundTheory.LocalField.addVal_discr_eq_sum_irrChars {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝒪[K] 𝒪[L]) :
    ∃ n : ℕ, IsDiscreteValuationRing.addVal 𝒪[K] (Algebra.discr 𝒪[K] b) = n ∧
      (n : ℂ) = ∑ χ ∈ irrChars (L ≃ₐ[K] L), χ 1 * charArtinConductor K L χ := by sorry
