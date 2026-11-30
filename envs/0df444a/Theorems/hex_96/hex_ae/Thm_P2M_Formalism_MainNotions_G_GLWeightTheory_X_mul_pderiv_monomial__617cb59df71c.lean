-- Prove2me | Theorems.hex_96.hex_ae.Thm_P2M_Formalism_MainNotions_G_GLWeightTheory_X_mul_pderiv_monomial__617cb59df71c
-- name    : P2M_Formalism_MainNotions_G_GLWeightTheory_X_mul_pderiv_monomial__617cb59df71c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:05.635407+00:00
-- url     : https://prove2.me/theorems/96aeffdc-e7f7-5eaf-b389-bfa7748d8b83
-- title:
--   P2 M Formalism Main Notions G GLWeight Theory X mul pderiv monomial  617cb59df71c: P2 M Formalism Main Notions G GLWeight Theory X mul pderiv monomial  617cb59df71c
-- statement:
--   The P2 M Formalism Main Notions G GLWeight Theory X mul pderiv monomial  617cb59df71c construction uses the P2 M Formalism Main Notions G GLWeight Theory X mul pderiv monomial  617cb59df71c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L91-L99

import Definitions.hex_23.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerSumSucc
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}

theorem P2M_Formalism_MainNotions_G_GLWeightTheory_X_mul_pderiv_monomial__617cb59df71c {σ : Type*} (v : σ) (m : σ →₀ ℕ) (c : R) :
    X v * pderiv v (monomial m c) = ((m v : ℕ) : R) • monomial m c := by sorry

alias «Formalism».«MainNotions».«G».«GLWeightTheory».«X_mul_pderiv_monomial'» := P2M_Formalism_MainNotions_G_GLWeightTheory_X_mul_pderiv_monomial__617cb59df71c
