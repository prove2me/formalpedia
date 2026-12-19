-- Prove2me | Theorems.hex_4d.hex_6d.Thm_UpperTheory_V_Cu_RankFourTwistExistence_grpF
-- name    : UpperTheory.V.Cu.RankFourTwistExistence.grpF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:53:57.761785+00:00
-- url     : https://prove2.me/theorems/4d6dea9c-6962-5b4a-b8a6-cc7da583df42
-- title:
--   Rank Four Twist Existence: grp F
-- statement:
--   The Rank Four Twist Existence construction uses the grp F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/EqOfRd.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/EqOfRd.lean#L46-L51

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_75.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSquareRootCharacter
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_DirGPowOne
import Definitions.hex_f1.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_EqOfRd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.RankFourTwistExistence

theorem UpperTheory.V.Cu.RankFourTwistExistence.grpF {M : Type} [CommGroup M] (η ω ξ ψ : M) (e k : ℤ) :
    (η ^ (e + 2 - k)) ^ 2 * ((η ^ 2 * ω) ^ (k - 1) * (ξ * ψ)) =
      η ^ 2 * ω * ω⁻¹ * ξ * ((η ^ 2 * ω) ^ e * ψ) * (ω ^ (k - 1) * (ω ^ e)⁻¹) := by sorry
