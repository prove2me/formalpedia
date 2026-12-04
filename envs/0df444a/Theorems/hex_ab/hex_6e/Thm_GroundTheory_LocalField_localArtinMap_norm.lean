-- Prove2me | Theorems.hex_ab.hex_6e.Thm_GroundTheory_LocalField_localArtinMap_norm
-- name    : GroundTheory.LocalField.localArtinMap_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:50.490508+00:00
-- url     : https://prove2.me/theorems/ab6e3fab-c3ae-552e-b05a-ee1ab0111922
-- title:
--   Local Field: local Artin Map norm
-- statement:
--   The Local Field construction uses the local Artin Map norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/MainTheorem.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/MainTheorem.lean#L52-L61

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_79.hex_20.Def_GroundTheory_LocalFields_LocalArtinCompletion
import Definitions.hex_63.hex_ce.Def_GroundTheory_LocalFields_LocalArtinFunctoriality
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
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
open ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']

theorem GroundTheory.LocalField.localArtinMap_norm [Algebra K K'] [ValuativeExtension K K'] [FiniteDimensional K K']
    [Algebra.IsSeparable K K'] {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra K' Ω]
    [IsScalarTower K K' Ω] [IsSepClosure K' Ω] (x : K'ˣ) {y : Ω} :
    have := isSepClosure_of_isSeparable K K' Ω
    ∀ hy : y ∈ maximalAbelianExtension K Ω,
      ((localArtinMap K' Ω x ⟨y, maximalAbelianExtension_le_of_algebra hy⟩ :
        maximalAbelianExtension K' Ω) : Ω) =
        ((localArtinMap K Ω (normUnits K K' x) ⟨y, hy⟩ : maximalAbelianExtension K Ω) : Ω) := by sorry
