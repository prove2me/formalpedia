-- Prove2me | Theorems.hex_b2.hex_d8.Thm_GlobalTheory_dense_fromSpec_image_of_sInf_asIdeal_eq_bot
-- name    : GlobalTheory.dense_fromSpec_image_of_sInf_asIdeal_eq_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:39:35.198215+00:00
-- url     : https://prove2.me/theorems/b2d8f18f-3589-51d0-82f3-23ab48e1ab45
-- title:
--   Global Theory: dense from Spec image of s Inf as Ideal eq bot
-- statement:
--   The Global Theory construction uses the dense from Spec image of s Inf as Ideal eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseFromSpecImageOfSInfAsIdealEqBot.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseFromSpecImageOfSInfAsIdealEqBot.lean#L9-L33

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_38.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseFromSpecImageOfSInfAsIdealEqBot
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory

theorem GlobalTheory.dense_fromSpec_image_of_sInf_asIdeal_eq_bot :
    ∀ (X : Scheme.{0}) [IsIntegral X] (V : X.Opens) (hV : IsAffineOpen V), (V : Set X).Nonempty →
    ∀ (M : Set (PrimeSpectrum Γ(X, V))), sInf (PrimeSpectrum.asIdeal '' M) = ⊥ → Dense (hV.fromSpec '' M) := by sorry
