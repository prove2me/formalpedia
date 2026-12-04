-- Prove2me | Theorems.hex_be.hex_31.Thm_GroundTheory_Global_normResidueSymbol_norm
-- name    : GroundTheory.Global.normResidueSymbol_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:44.700178+00:00
-- url     : https://prove2.me/theorems/be319803-9192-5a29-94f7-22bd72be2fc4
-- title:
--   Global: norm Residue Symbol norm
-- statement:
--   The Global construction uses the norm Residue Symbol norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/FunctorialLocal.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/FunctorialLocal.lean#L60-L71

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_68.hex_53.Def_GroundTheory_LocalFields_LocalArtinAbstractField
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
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
open LocalField
noncomputable section
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] {M : Type*} [Field M] [Algebra k M] [FiniteDimensional k M] [IsGalois k M]
  [IsMulCommutative (M ≃ₐ[k] M)]
variable {k' : Type*} [Field k'] [ValuativeRel k'] [TopologicalSpace k']
  [IsNonarchimedeanLocalField k'] [CharZero k'] [Algebra k k'] [ValuativeExtension k k']
  [FiniteDimensional k k']
  {M' : Type*} [Field M'] [Algebra k' M'] [Algebra k M'] [IsScalarTower k k' M']
  [FiniteDimensional k' M'] [IsGalois k' M'] [IsMulCommutative (M' ≃ₐ[k'] M')]

theorem GroundTheory.Global.normResidueSymbol_norm (j : M →ₐ[k] M') (x : k'ˣ) (z : M) :
    normResidueSymbol k' M' x (j z) = j (normResidueSymbol k M (normUnits k k' x) z) := by sorry
