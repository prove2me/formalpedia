-- Prove2me | Theorems.hex_5b.hex_1d.Thm_GlobalTheory_HilbertThetaSeries_reAt_sub_place
-- name    : GlobalTheory.HilbertThetaSeries.reAt_sub_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:58:51.626007+00:00
-- url     : https://prove2.me/theorems/5b1d44e0-580d-5407-adc4-f14673cb7779
-- title:
--   Hilbert Theta Series: re At sub place
-- statement:
--   The Hilbert Theta Series construction uses the re At sub place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/TotallyPositiveSummandsWithDenominatorFinite.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/TotallyPositiveSummandsWithDenominatorFinite.lean#L16-L19

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_a9.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_TotallyPositiveSummandsWithDenominatorFinite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open GlobalTheory GlobalTheory.HilbertThetaSeries

theorem GlobalTheory.HilbertThetaSeries.reAt_sub_place {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) (x y : F) :
    reAt v (x - y) = reAt v x - reAt v y := by sorry
