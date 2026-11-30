-- Prove2me | Theorems.hex_84.hex_86.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_minpow
-- name    : PI.UnitaryGroupMassFormula.CntFormula.FC.minpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:28:05.276615+00:00
-- url     : https://prove2.me/theorems/8486588d-6897-53b3-ba7e-45c5c8ee4715
-- title:
--   FC: minpow
-- statement:
--   The FC construction uses the minpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean#L274-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean#L274-L314

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}

theorem PI.UnitaryGroupMassFormula.CntFormula.FC.minpow (hR : RedData ϖ k r n b Λ) (hϖ : Irreducible ϖ)
    (o3 : ∀ x ∈ M.L.O, x ≠ 0 → ∃ j : ℕ, ∃ u ∈ M.L.O, (∃ w ∈ M.L.O, u * w = 1) ∧
      x = algebraMap F E ϖ ^ j * u) {ι : Type} (h : ι → E) (hh : ∀ a, h a ∈ M.L.O)
    (a0 : ι) (ha0 : h a0 ≠ 0) :
    ∃ j : ℕ, ∃ z : ι → E, ∃ hz : ∀ a, z a ∈ M.L.O, (∀ a, h a = algebraMap F E (ϖ : F) ^ j * z a) ∧
      ∃ a1, r ⟨z a1, hz a1⟩ ≠ 0 := by sorry
