-- Prove2me | Theorems.hex_87.hex_69.Thm_Formalism_CohomologicalDescent_Symmetrization_exists_mvPolynomial_algHom_commuting
-- name    : Formalism.CohomologicalDescent.Symmetrization.exists_mvPolynomial_algHom_commuting
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:31:31.682846+00:00
-- url     : https://prove2.me/theorems/87690766-9088-5ed1-bfe4-d9ca2fb060fc
-- title:
--   Symmetrization: exists mv Polynomial alg Hom commuting
-- statement:
--   The Symmetrization construction uses the exists mv Polynomial alg Hom commuting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L181-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L181-L191

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
open scoped IsMulCommutative

theorem Formalism.CohomologicalDescent.Symmetrization.exists_mvPolynomial_algHom_commuting {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] {n : ℕ} (c : Fin n → Module.End O M)
    (hc : ∀ a b, Commute (c a) (c b)) :
    ∃ φ : MvPolynomial (Fin n) O →ₐ[O] Module.End O M,
      (∀ a, φ (MvPolynomial.X a) = c a) ∧ ∀ p, φ p ∈ Algebra.adjoin O (Set.range c) := by sorry
