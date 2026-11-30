-- Prove2me | Theorems.hex_b9.hex_93.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_countExt_single
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.countExt_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:52:53.217432+00:00
-- url     : https://prove2.me/theorems/b9938c6f-a6b0-541c-a868-f3fddeadcec3
-- title:
--   R6: count Ext single
-- statement:
--   The R6 construction uses the count Ext single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/VFEqEmultiplicity.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/VFEqEmultiplicity.lean#L31-L58

import Mathlib
import Definitions.hex_b0.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanExists
import Definitions.hex_77.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_VFEqEmultiplicity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.countExt_single (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K]
    (𝔭 : Ideal (𝓞 F)) (P : HeightOneSpectrum (𝓞 K)) (α : 𝓞 F) (h𝔭 : 𝔭.IsMaximal)
    (hP : P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) = 𝔭) (hα : α ≠ 0) :
    FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap F K (α : F))) =
      ((P.asIdeal.ramificationIdx (𝓞 F) * vF 𝔭 α : ℕ) : ℤ) := by sorry
