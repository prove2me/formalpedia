-- Prove2me | Theorems.hex_8f.hex_08.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_lowK_add_rhoC_sub
-- name    : Formalism.MainNotions.DiscreteSeriesWeylDimension.lowK_add_rhoC_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:33.049038+00:00
-- url     : https://prove2.me/theorems/8f0820b4-f23c-5125-927e-f12eb79e5d71
-- title:
--   Discrete Series Weyl Dimension: low K add rho C sub
-- statement:
--   The Discrete Series Weyl Dimension construction uses the low K add rho C sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean#L142-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean#L142-L164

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

theorem Formalism.MainNotions.DiscreteSeriesWeylDimension.lowK_add_rhoC_sub {N : ℕ} (ε : Fin N → Bool) (lam : Fin N → ℝ) {a b : Fin N} (hab : a < b) (he : ε a = ε b) :
    (Formalism.QuantumDeterminants.lowK ε lam + Formalism.REAL.rhoC ε) a - (Formalism.QuantumDeterminants.lowK ε lam + Formalism.REAL.rhoC ε) b =
      lam a - lam b + ((Finset.univ.filter (fun c => a < c ∧ c < b ∧ ε c ≠ ε a)).card : ℝ) := by sorry
