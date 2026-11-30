-- Prove2me | Theorems.hex_6f.hex_c2.Thm_GroundTheory_Global_normResidueSymbol_spec
-- name    : GroundTheory.Global.normResidueSymbol_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:25:57.164238+00:00
-- url     : https://prove2.me/theorems/6fc2d353-006e-5f69-9284-7e552a73d1fe
-- title:
--   Global: norm Residue Symbol spec
-- statement:
--   The Global construction uses the norm Residue Symbol spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean#L96-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean#L96-L116

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField SemiLocal
open scoped Pointwise
noncomputable section
variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] (M : Type*) [Field M] [Algebra k M] [FiniteDimensional k M]
variable [IsGalois k M] [IsMulCommutative (M ≃ₐ[k] M)]
variable {k M}

theorem GroundTheory.Global.normResidueSymbol_spec (i : M →ₐ[k] AlgebraicClosure k) {x : kˣ}
    {τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k}
    (hτ : (τ : TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) =
      LocalField.localReciprocityLimit k (AlgebraicClosure k) x) (y : M) :
    i (normResidueSymbol k M x y) = τ (i y) := by sorry
