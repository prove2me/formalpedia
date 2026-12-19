-- Prove2me | Theorems.hex_4e.hex_c3.Thm_GlobalTheory_HilbertThetaSeries_RatPts_pInf_algebraMap
-- name    : GlobalTheory.HilbertThetaSeries.RatPts.pInf_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:38:38.02743+00:00
-- url     : https://prove2.me/theorems/4ec3041e-58fb-5895-badb-043f2196a984
-- title:
--   Rat Pts: p Inf algebra Map
-- statement:
--   The Rat Pts construction uses the p Inf algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/RationalGL2InfiniteFiniteFactor.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/RationalGL2InfiniteFiniteFactor.lean#L9-L12

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_47.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsRatDetPos
import Definitions.hex_fb.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_RationalGL2InfiniteFiniteFactor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_CuspRep_pInf_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.RatPts

theorem GlobalTheory.HilbertThetaSeries.RatPts.pInf_algebraMap (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (x : F) :
    TR.pInf F (algebraMap F (Ad F) x) = rhom x := by sorry
