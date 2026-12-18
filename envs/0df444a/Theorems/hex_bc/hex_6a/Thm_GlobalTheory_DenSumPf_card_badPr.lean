-- Prove2me | Theorems.hex_bc.hex_6a.Thm_GlobalTheory_DenSumPf_card_badPr
-- name    : GlobalTheory.DenSumPf.card_badPr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:38:21.76036+00:00
-- url     : https://prove2.me/theorems/bc6a4d1d-5abd-552f-8720-bbe2e412d815
-- title:
--   Den Sum Pf: card bad Pr
-- statement:
--   The Den Sum Pf construction uses the card bad Pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearCombinationLogBoundRealInequality.lean#L255-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearCombinationLogBoundRealInequality.lean#L255-L256

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.SqTop

theorem GlobalTheory.DenSumPf.card_badPr (D : D7) : (badPr D).card ≤ 5 := by sorry
