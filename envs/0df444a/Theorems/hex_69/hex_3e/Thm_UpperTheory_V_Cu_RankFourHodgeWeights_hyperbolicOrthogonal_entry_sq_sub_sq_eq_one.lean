-- Prove2me | Theorems.hex_69.hex_3e.Thm_UpperTheory_V_Cu_RankFourHodgeWeights_hyperbolicOrthogonal_entry_sq_sub_sq_eq_one
-- name    : UpperTheory.V.Cu.RankFourHodgeWeights.hyperbolicOrthogonal_entry_sq_sub_sq_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:48:36.713651+00:00
-- url     : https://prove2.me/theorems/693e1501-f3a5-5c2e-b495-70ce7202c188
-- title:
--   Rank Four Hodge Weights: hyperbolic Orthogonal entry sq sub sq eq one
-- statement:
--   The Rank Four Hodge Weights construction uses the hyperbolic Orthogonal entry sq sub sq eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/HyperbolicOrthogonalEntrySqSubSqEqOne.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/HyperbolicOrthogonalEntrySqSubSqEqOne.lean#L41-L46

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_5e.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_HyperbolicOrthogonalEntrySqSubSqEqOne
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.RankFourHodgeWeights
variable {R : Type} [CommRing R]

theorem UpperTheory.V.Cu.RankFourHodgeWeights.hyperbolicOrthogonal_entry_sq_sub_sq_eq_one (t : M2 R) (h : tᵀ * !![1, 0; 0, -1] * t = !![1, 0; 0, -1]) (ht2 : t 1 0 = t 0 1) :
    t 0 0 * t 0 0 - t 0 1 * t 0 1 = 1 := by sorry
