-- Prove2me | Theorems.hex_59.hex_10.Thm_GroundTheory_Global_restrictScalarsHom_apply
-- name    : GroundTheory.Global.restrictScalarsHom_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:23:38.612517+00:00
-- url     : https://prove2.me/theorems/59101c5b-2c61-509c-b4ff-52941d074e03
-- title:
--   Global: restrict Scalars Hom apply
-- statement:
--   The Global construction uses the restrict Scalars Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Functorial.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Functorial.lean#L24-L25

import Mathlib
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_c9.hex_26.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialInfinite
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply


set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField AdeleBaseChange IdeleGroup
noncomputable section
variable {K K' L L' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra K K'] [Algebra K L] [Algebra K L']
  [Algebra K' L'] [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
omit [NumberField K] [NumberField K'] [NumberField L']

theorem GroundTheory.Global.restrictScalarsHom_apply (σ : L' ≃ₐ[K'] L') : restrictScalarsHom K σ = σ.restrictScalars K := by sorry

attribute [defeq] GroundTheory.Global.restrictScalarsHom_apply
