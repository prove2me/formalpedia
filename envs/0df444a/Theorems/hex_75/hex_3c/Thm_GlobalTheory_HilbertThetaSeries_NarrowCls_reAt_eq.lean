-- Prove2me | Theorems.hex_75.hex_3c.Thm_GlobalTheory_HilbertThetaSeries_NarrowCls_reAt_eq
-- name    : GlobalTheory.HilbertThetaSeries.NarrowCls.reAt_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:02:16.104477+00:00
-- url     : https://prove2.me/theorems/753c4157-f91b-5820-8ef2-8550dc1fd732
-- title:
--   Narrow Cls: re At eq
-- statement:
--   The Narrow Cls construction uses the re At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/FiniteNarrowIdeleClassesAndUnitsModSquares.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/FiniteNarrowIdeleClassesAndUnitsModSquares.lean#L60-L63

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_65.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HCFFromRecipB
import Definitions.hex_e1.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_FiniteNarrowIdeleClassesAndUnitsModSquares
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
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.NarrowCls
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.NarrowCls.reAt_eq (v : InfinitePlace F) (x : F) :
    reAt v x = InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) x := by sorry
