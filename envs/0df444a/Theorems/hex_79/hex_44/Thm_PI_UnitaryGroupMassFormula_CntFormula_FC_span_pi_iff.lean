-- Prove2me | Theorems.hex_79.hex_44.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_span_pi_iff
-- name    : PI.UnitaryGroupMassFormula.CntFormula.FC.span_pi_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:03:50.897139+00:00
-- url     : https://prove2.me/theorems/7944b304-5acf-58d1-b1f5-780db46e6f75
-- title:
--   FC: span pi iff
-- statement:
--   The FC construction uses the span pi iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramCondIff.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramCondIff.lean#L19-L26

import Mathlib
import Definitions.hex_22.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IndepOf
import Definitions.hex_28.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramCondIff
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

theorem PI.UnitaryGroupMassFormula.CntFormula.FC.span_pi_iff (hR : RedData ϖ k r n b Λ) (x : M.L.O) :
    (x : E) ∈ Submodule.span M.L.O {algebraMap F E (ϖ : F)} ↔ r x = 0 := by sorry
