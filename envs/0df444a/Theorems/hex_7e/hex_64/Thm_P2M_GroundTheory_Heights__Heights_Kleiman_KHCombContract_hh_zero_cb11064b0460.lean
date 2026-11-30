-- Prove2me | Theorems.hex_7e.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_hh_zero_cb11064b0460
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_hh_zero_cb11064b0460
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:26:52.984264+00:00
-- url     : https://prove2.me/theorems/7e64e8ab-b643-42d4-ae97-82f2d733a24b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHComb Contract hh zero cb11064b0460: P2 M Ground Theory Heights  Heights Kleiman KHComb Contract hh zero cb11064b0460
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHComb Contract hh zero cb11064b0460 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHComb Contract hh zero cb11064b0460 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCombContract.lean#L284-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCombContract.lean#L284-L287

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_hh_zero_cb11064b0460 (J : ∀ k, Finset (ι k)) (k : K) (i₀ : ι k) (m : ℕ) : hh J k i₀ m (0 : CombC S J (m + 1)) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCombContract».«hh_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_hh_zero_cb11064b0460
