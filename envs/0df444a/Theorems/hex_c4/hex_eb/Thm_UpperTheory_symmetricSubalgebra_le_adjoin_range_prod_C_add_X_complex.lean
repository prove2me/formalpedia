-- Prove2me | Theorems.hex_c4.hex_eb.Thm_UpperTheory_symmetricSubalgebra_le_adjoin_range_prod_C_add_X_complex
-- name    : UpperTheory.symmetricSubalgebra_le_adjoin_range_prod_C_add_X_complex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:14.341539+00:00
-- url     : https://prove2.me/theorems/c4eb5686-39e7-59a8-8681-c41dd747f5ee
-- title:
--   Upper Theory: symmetric Subalgebra le adjoin range prod C add X complex
-- statement:
--   The Upper Theory construction uses the symmetric Subalgebra le adjoin range prod C add X complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SymmetricSubalgebraLeAdjoinRangeProdCAddXComplex.lean#L6-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SymmetricSubalgebraLeAdjoinRangeProdCAddXComplex.lean#L6-L51

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Definitions.hex_9c.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SymmetricSubalgebraLeAdjoinRangeProdCAddXComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open MvPolynomial

theorem UpperTheory.symmetricSubalgebra_le_adjoin_range_prod_C_add_X_complex :
    ∀ n : ℕ, MvPolynomial.symmetricSubalgebra (Fin n) ℂ ≤ Algebra.adjoin ℂ (Set.range fun u : ℂ => ∏ k : Fin n, (MvPolynomial.C u + MvPolynomial.X k : MvPolynomial (Fin n) ℂ)) := by sorry
