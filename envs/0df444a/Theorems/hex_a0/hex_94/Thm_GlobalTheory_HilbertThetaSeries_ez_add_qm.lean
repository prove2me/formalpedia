-- Prove2me | Theorems.hex_a0.hex_94.Thm_GlobalTheory_HilbertThetaSeries_ez_add_qm
-- name    : GlobalTheory.HilbertThetaSeries.ez_add_qm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:18:47.815537+00:00
-- url     : https://prove2.me/theorems/a0949eed-1136-5e26-ba6e-543ecac58f4c
-- title:
--   Hilbert Theta Series: ez add qm
-- statement:
--   The Hilbert Theta Series construction uses the ez add qm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/QExpansionMulFiniteConvolution.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/QExpansionMulFiniteConvolution.lean#L13-L15

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_a9.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_TotallyPositiveSummandsWithDenominatorFinite
import Definitions.hex_86.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_QExpansionMulFiniteConvolution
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

theorem GlobalTheory.HilbertThetaSeries.ez_add_qm {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (x y : F) (z : Hn F) :
    ez (x + y) z = ez x z * ez y z := by sorry
