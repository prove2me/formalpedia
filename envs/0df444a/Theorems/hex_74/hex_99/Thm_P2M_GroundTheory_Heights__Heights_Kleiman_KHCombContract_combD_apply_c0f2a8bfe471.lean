-- Prove2me | Theorems.hex_74.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_combD_apply_c0f2a8bfe471
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_combD_apply_c0f2a8bfe471
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:13:44.227423+00:00
-- url     : https://prove2.me/theorems/74993d6e-32de-4f95-b42b-bb0059a9ad83
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHComb Contract comb D apply c0f2a8bfe471: P2 M Ground Theory Heights  Heights Kleiman KHComb Contract comb D apply c0f2a8bfe471
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHComb Contract comb D apply c0f2a8bfe471 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHComb Contract comb D apply c0f2a8bfe471 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCombContract.lean#L234-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCombContract.lean#L234-L243

import Mathlib
import Definitions.hex_4e.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombContractSt
import Definitions.hex_97.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCombContract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KHFree
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCombContract
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {S : Type} [CommRing S]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_combD_apply_c0f2a8bfe471 (J : ∀ k, Finset (ι k)) (n : ℕ) (φ : CombC S J n) (I : CombCell ι J (n + 1)) :
    combD S J n φ I = tD (ext J n φ) I.1.1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCombContract».«combD_apply» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_combD_apply_c0f2a8bfe471
