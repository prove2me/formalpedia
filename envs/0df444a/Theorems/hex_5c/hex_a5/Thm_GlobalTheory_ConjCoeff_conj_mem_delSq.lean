-- Prove2me | Theorems.hex_5c.hex_a5.Thm_GlobalTheory_ConjCoeff_conj_mem_delSq
-- name    : GlobalTheory.ConjCoeff.conj_mem_delSq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:01:01.671254+00:00
-- url     : https://prove2.me/theorems/5ca58940-998f-532d-ba8b-ff11688f16eb
-- title:
--   Conj Coeff: conj mem del Sq
-- statement:
--   The Conj Coeff construction uses the conj mem del Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConjCoefficientsWeylModuleRowActNormFock.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConjCoefficientsWeylModuleRowActNormFock.lean#L13-L25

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

theorem GlobalTheory.ConjCoeff.conj_mem_delSq {n : ℕ} (lam : DomWeight n) {p : MvPolynomial (Fin n × Fin n) ℂ}
    (hp : p ∈ delSq ℂ n lam) : MvPolynomial.map (starRingEnd ℂ) p ∈ delSq ℂ n lam := by sorry
