-- Prove2me | Theorems.hex_bd.hex_46.Thm_GroundTheory_Global_exists_ord_eq_one_units
-- name    : GroundTheory.Global.exists_ord_eq_one_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:11.988315+00:00
-- url     : https://prove2.me/theorems/bd461a94-10d5-5165-bcd3-e1f46f43d8f9
-- title:
--   Global: exists ord eq one units
-- statement:
--   The Global construction uses the exists ord eq one units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L24-L27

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
omit [CharZero k] [IsGalois k M] [IsMulCommutative (M ≃ₐ[k] M)] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [ValuativeExtension k M] [FiniteDimensional k M]
variable (k)

theorem GroundTheory.Global.exists_ord_eq_one_units : ∃ π : kˣ, ord (π : k) = 1 := by sorry
