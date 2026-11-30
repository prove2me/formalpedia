-- Prove2me | Theorems.hex_b7.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ig_ellA_continuous
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.ig_ellA_continuous
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:50:44.567982+00:00
-- url     : https://prove2.me/theorems/b75353d4-0b61-5e94-befb-d9c4316840f1
-- title:
--   A: ig ell A continuous
-- statement:
--   The A construction uses the ig ell A continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/IntegrandA.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/IntegrandA.lean#L27-L34

import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_PsiGen
import Definitions.hex_34.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_IntegrandA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.ig_ellA_continuous (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (a : Fin r) :
    Continuous fun g : Lap.Mat k r => Formalism.MainNotions.S.ellA k r z g a := by sorry
