-- Prove2me | Theorems.hex_a7.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_EcL_br
-- name    : ReciprocityTheory.ChartRestriction.DS.SmDerA.EcL_br
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:18:40.998708+00:00
-- url     : https://prove2.me/theorems/a724c08d-7634-5e6f-a087-cdd7e921eee7
-- title:
--   Sm Der A: Ec L br
-- statement:
--   The Sm Der A construction uses the Ec L br property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L317-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L317-L336

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.SmDerA.EcL_br (hσ : IsURepOn (UJset ε) σ) (Z W : Matrix (Fin n) (Fin n) ℂ) :
    EcL hσ Z * EcL hσ W - EcL hσ W * EcL hσ Z = EcL hσ (Z * W - W * Z) := by sorry
