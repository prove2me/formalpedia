-- Prove2me | Theorems.hex_60.hex_3a.Thm_GlobalTheory_Kg_coIpStd_zero
-- name    : GlobalTheory.Kg.coIpStd_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:04:08.79252+00:00
-- url     : https://prove2.me/theorems/603aafa4-0768-4687-8f0c-425c040e2ed3
-- title:
--   Kg: co Ip Std zero
-- statement:
--   The Kg construction uses the co Ip Std zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L41-L43

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
variable {R : Type} [Field R] [Algebra R ℂ] {P M : Type} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module ℂ M]
  [Module R M] [IsScalarTower R ℂ M]

theorem GlobalTheory.Kg.coIpStd_zero {J : Type} [Fintype J] (e : J → P) (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (f g : P [⋀^Fin 0]→ₗ[R] M) :
    coIpStd e H f g = coIp e H f g := by sorry
