-- Prove2me | Theorems.hex_8e.hex_02.Thm_UpperTheory_N_family_bound_at_two_three_of_local_bounds
-- name    : UpperTheory.N.family_bound_at_two_three_of_local_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:58:53.342947+00:00
-- url     : https://prove2.me/theorems/8e024257-72be-58ab-b077-15afb2cb9a82
-- title:
--   N: family bound at two three of local bounds
-- statement:
--   The N construction uses the family bound at two three of local bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FamilyBoundAtTwoThreeOfLocalBounds.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FamilyBoundAtTwoThreeOfLocalBounds.lean#L37-L54

import Definitions.hex_bc.hex_9c.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowThreeC
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleParametersFamilyConstStatement
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicArithmetic_ResidueCharacters_FamilyBoundAtTwoThreeOfLocalBounds
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N

theorem UpperTheory.N.family_bound_at_two_three_of_local_bounds (h3qd : ∀ D : D7, 3 ≠ D.host.q ∧ 3 ≠ D.host.d)
    (h2 : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ RowTwoC A B) (h3 : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ RowThreeC A B)
    {eps : ℝ} (Fm : FamP eps) : BoundAtTwoAndThreeForFamily Fm := by sorry
