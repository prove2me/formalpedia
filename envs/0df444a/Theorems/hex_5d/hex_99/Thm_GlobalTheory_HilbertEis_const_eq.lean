-- Prove2me | Theorems.hex_5d.hex_99.Thm_GlobalTheory_HilbertEis_const_eq
-- name    : GlobalTheory.HilbertEis.const_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:03:13.32111+00:00
-- url     : https://prove2.me/theorems/5d99c7a1-30d9-5297-8936-f12b792d6a81
-- title:
--   Hilbert Eis: const eq
-- statement:
--   The Hilbert Eis construction uses the const eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinExpansionOfLipschitzHeckeZeta.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinExpansionOfLipschitzHeckeZeta.lean#L47-L59

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e8.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceDualDifferent
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinSeriesLatticeDifferentiableOnStatement
import Definitions.hex_af.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumHilbertEisensteinConstantTermPartialZetaStatement
import Definitions.hex_9d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinNonconstantTermsHasSumStatement
import Definitions.hex_08.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GammaRealFunctionalEquationConstantEvenIntegerStatement
import Definitions.hex_ea.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinExpansionOfLipschitzHeckeZeta
import Theorems.hex_cc.hex_7c.Thm_GlobalTheory_KS_EpsDer_const_eq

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

theorem GlobalTheory.HilbertEis.const_eq (F : Type) [Field F] [NumberField F] (𝔞 : Frac F) (k : ℕ) :
    cK F k * (dF F * nrm 𝔞) ^ k / omegaFactor 𝔞 ^ k =
      ((k - 1).factorial : ℝ) ^ Module.finrank ℚ F * dF F ^ ((k : ℝ) - 1 / 2) := by sorry
