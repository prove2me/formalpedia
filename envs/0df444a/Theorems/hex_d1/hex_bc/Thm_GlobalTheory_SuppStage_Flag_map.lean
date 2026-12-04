-- Prove2me | Theorems.hex_d1.hex_bc.Thm_GlobalTheory_SuppStage_Flag_map
-- name    : GlobalTheory.SuppStage.Flag.map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:16:31.715642+00:00
-- url     : https://prove2.me/theorems/d1bc4c4a-a077-56c1-8b8f-326b9db84d92
-- title:
--   Flag: map
-- statement:
--   The Flag construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharInCuspidalSupportOfJacquetSubquotientFactor.lean#L52-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharInCuspidalSupportOfJacquetSubquotientFactor.lean#L52-L88

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ab.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharInCuspidalSupportOfJacquetSubquotientFactor
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SuppStage
variable {G G' X X' A : Type} [Group G] [Group G'] [AddCommGroup X] [Module ℂ X] [AddCommGroup X']
  [Module ℂ X']

theorem GlobalTheory.SuppStage.Flag.map {π : Representation ℂ G X} {π' : Representation ℂ G X'} {L : Set G} {Γ : Type} [Group Γ]
    (s : Γ →* G) (H : Subgroup Γ) {ι : A → G} {χ : A → ℂ} (h : Flag π L (s '' H) ι χ)
    (φ : π.IntertwiningMap π') (hφ : Function.Injective φ)
    (hL : ∀ g ∈ L, ∀ u ∈ H, ∃ u' ∈ H, g * s u = s u' * g)
    (hex : ∀ x, φ x ∈ twKer (π'.comp s) H 1 → x ∈ twKer (π.comp s) H 1) :
    Flag π' L (s '' H) ι χ := by sorry
