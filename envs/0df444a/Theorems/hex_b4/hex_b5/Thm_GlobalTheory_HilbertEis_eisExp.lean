-- Prove2me | Theorems.hex_b4.hex_b5.Thm_GlobalTheory_HilbertEis_eisExp
-- name    : GlobalTheory.HilbertEis.eisExp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:49.382214+00:00
-- url     : https://prove2.me/theorems/b4b57943-6384-5839-9244-1d8d55ef2962
-- title:
--   Hilbert Eis: eis Exp
-- statement:
--   The Hilbert Eis construction uses the eis Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinExpansionOfLipschitzHeckeZeta.lean#L61-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinExpansionOfLipschitzHeckeZeta.lean#L61-L99

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e8.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceDualDifferent
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinSeriesLatticeDifferentiableOnStatement
import Definitions.hex_af.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumHilbertEisensteinConstantTermPartialZetaStatement
import Definitions.hex_9d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinNonconstantTermsHasSumStatement
import Definitions.hex_08.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GammaRealFunctionalEquationConstantEvenIntegerStatement
import Definitions.hex_ea.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinExpansionOfLipschitzHeckeZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.LatVal GlobalTheory.LatJet
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HilbertEis

theorem GlobalTheory.HilbertEis.eisExp : GlobalTheory.IndefiniteRowSideFullHecke.TraceDualDifferent.Lipschitz → HeckeWeightTwo → GlobalTheory.Published.PartialZetaFunctionalEquation → EisExp := by sorry
