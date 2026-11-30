-- Prove2me | Theorems.hex_bc.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_DifferentialActionLinearity_CW_dsigW_smul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW.dsigW_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:08.644851+00:00
-- url     : https://prove2.me/theorems/bc027e74-a53d-4556-9b71-8650d704cd80
-- title:
--   CW: dsig W smul
-- statement:
--   The CW construction uses the dsig W smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/DifferentialAction/DifferentialActionLemma/DsigWSmul.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/DifferentialAction/DifferentialActionLemma/DsigWSmul.lean#L30-L43

import Mathlib
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0e.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_DifferentialAction_DifferentialActionLemma_DsigWSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW.dsigW_smul (hU : IsURepOn (UH (Hpk k r)) σ) (c : ℂ) {a : H} (ha : a ∈ smoothVecs (k := k) (r := r) σ)
    (W : List (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)) (hW : ∀ X ∈ W, InLieHpk k r X) :
    dsigW (k := k) (r := r) σ W (c • a) = c • dsigW (k := k) (r := r) σ W a := by sorry
