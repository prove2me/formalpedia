-- Prove2me | Theorems.hex_9a.hex_69.Thm_GroundTheory_Global_natCard_quotient_range_normUnits
-- name    : GroundTheory.Global.natCard_quotient_range_normUnits
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:35.376257+00:00
-- url     : https://prove2.me/theorems/9a6961a2-f9c5-531b-a1eb-47848fddcadf
-- title:
--   Global: nat Card quotient range norm Units
-- statement:
--   The Global construction uses the nat Card quotient range norm Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L37-L42

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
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
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra k M] [ValuativeExtension k M] [FiniteDimensional k M]
  [IsGalois k M] [IsMulCommutative (M ≃ₐ[k] M)]
omit [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension k M]

theorem GroundTheory.Global.natCard_quotient_range_normUnits :
    Nat.card (kˣ ⧸ (normUnits k M).range) = Module.finrank k M := by sorry
