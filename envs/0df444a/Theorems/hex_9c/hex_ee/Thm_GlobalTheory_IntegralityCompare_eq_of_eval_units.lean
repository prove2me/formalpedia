-- Prove2me | Theorems.hex_9c.hex_ee.Thm_GlobalTheory_IntegralityCompare_eq_of_eval_units
-- name    : GlobalTheory.IntegralityCompare.eq_of_eval_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:45:38.498286+00:00
-- url     : https://prove2.me/theorems/9cee73e3-0f85-4429-b129-302331cc6ab7
-- title:
--   Integrality Compare: eq of eval units
-- statement:
--   The Integrality Compare construction uses the eq of eval units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutomorphicFormFnInvIffTwistedSubstitutionMem.lean#L59-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutomorphicFormFnInvIffTwistedSubstitutionMem.lean#L59-L82

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicFormFnInvIffTwistedSubstitutionMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntegralityCompare
open MvPolynomial Formalism.L2.Forms

theorem GlobalTheory.IntegralityCompare.eq_of_eval_units {ι : Type} [Fintype ι] {n : ℕ} (Q : MvPolynomial (ι × Fin n × Fin n) ℂ)
    (hQ : ∀ x : ι → Matrix (Fin n) (Fin n) ℂ, (∀ τ, IsUnit (x τ).det) →
      eval (fun k : ι × Fin n × Fin n => x k.1 k.2.1 k.2.2) Q = 0) : Q = 0 := by sorry
