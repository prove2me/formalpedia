-- Prove2me | Theorems.hex_78.hex_33.Thm_GlobalTheory_ConjCoeff_fockF_conj
-- name    : GlobalTheory.ConjCoeff.fockF_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:53:55.573833+00:00
-- url     : https://prove2.me/theorems/78334027-a3ba-47a6-94ab-85425ed86b1e
-- title:
--   Conj Coeff: fock F conj
-- statement:
--   The Conj Coeff construction uses the fock F conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConjCoefficientsWeylModuleRowActNormFock.lean#L42-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConjCoefficientsWeylModuleRowActNormFock.lean#L42-L72

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_28.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjCoefficientsWeylModuleRowActNormFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjCoeff

theorem GlobalTheory.ConjCoeff.fockF_conj {σ : Type} (p q : MvPolynomial σ ℂ) :
    Formalism.REAL.fockF (MvPolynomial.map (starRingEnd ℂ) p) (MvPolynomial.map (starRingEnd ℂ) q) =
      Formalism.REAL.fockF q p := by sorry
