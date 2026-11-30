-- Prove2me | Theorems.hex_d6.hex_fd.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_dTauF_eq
-- name    : Formalism.MainNotions.DiscreteSeriesWeylDimension.dTauF_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:26:26.328421+00:00
-- url     : https://prove2.me/theorems/d6fd07eb-2c67-4f86-b3d4-c355e164ea0c
-- title:
--   Discrete Series Weyl Dimension: d Tau F eq
-- statement:
--   The Discrete Series Weyl Dimension construction uses the d Tau F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean#L166-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean#L166-L175

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Mathlib
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open scoped Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.DiscreteSeriesWeylDimension.dTauF_eq {N : ℕ} (ε : Fin N → Bool) (lam : Fin N → ℝ) :
    LocalBesselAndTopKernel.dTauF ε lam =
      (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b ∧ ε a = ε b),
        ((Formalism.QuantumDeterminants.lowK ε lam + Formalism.REAL.rhoC ε) a - (Formalism.QuantumDeterminants.lowK ε lam + Formalism.REAL.rhoC ε) b)) /
      ((∏ i ∈ Finset.range (LocalBesselAndTopKernel.nPl ε), (i.factorial : ℝ)) * ∏ i ∈ Finset.range (LocalBesselAndTopKernel.nMi ε), (i.factorial : ℝ)) := by sorry
