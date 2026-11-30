-- Prove2me | Theorems.hex_60.hex_ec.Thm_PI_UnitaryGroupMassFormula_CntFormula_common_mult
-- name    : PI.UnitaryGroupMassFormula.CntFormula.common_mult
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:54:40.995912+00:00
-- url     : https://prove2.me/theorems/60ec4377-3b2f-5501-8dad-689283dd9704
-- title:
--   Cnt Formula: common mult
-- statement:
--   The Cnt Formula construction uses the common mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CommonMult.lean#L46-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CommonMult.lean#L46-L72

import Mathlib
import Definitions.hex_00.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichESymmApply
import Definitions.hex_0e.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalTheoryWindows
import Definitions.hex_8d.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CommonMult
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.common_mult (D : Formalism.BasicNotions.D7) {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Submodule.IsLattice D.host.E Λ)
    (vs : Finset (VS D).V) (ks : Finset D.host.E) :
    ∃ n : ℤ, n ≠ 0 ∧ (∀ v ∈ vs, (n : D.host.E) • v ∈ Λ) ∧
      ∀ k ∈ ks, ∃ o : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E o = (n : D.host.E) * k := by sorry
