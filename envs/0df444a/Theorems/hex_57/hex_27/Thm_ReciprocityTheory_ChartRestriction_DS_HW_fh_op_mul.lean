-- Prove2me | Theorems.hex_57.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_op_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.fh_op_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:30:27.202827+00:00
-- url     : https://prove2.me/theorems/57277f2c-5dcd-53b2-abdc-50bd394610c6
-- title:
--   HW: fh op mul
-- statement:
--   The HW construction uses the fh op mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCA.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCA.lean#L33-L37

import Definitions.hex_47.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelDer
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

theorem ReciprocityTheory.ChartRestriction.DS.HW.fh_op_mul (τ : KG ε →* unitary (V →L[ℂ] V)) (k k' : KG ε) :
    ((τ (k * k') : unitary (V →L[ℂ] V)) : V →L[ℂ] V) =
      ((τ k : unitary (V →L[ℂ] V)) : V →L[ℂ] V).comp ((τ k' : unitary (V →L[ℂ] V)) : V →L[ℂ] V) := by sorry
