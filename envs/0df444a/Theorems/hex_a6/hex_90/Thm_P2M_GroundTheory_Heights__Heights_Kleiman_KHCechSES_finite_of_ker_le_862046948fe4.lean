-- Prove2me | Theorems.hex_a6.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_of_ker_le_862046948fe4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_of_ker_le_862046948fe4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:29:30.737317+00:00
-- url     : https://prove2.me/theorems/a6908e33-cb27-534c-8d1c-2eba5237f3fc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES finite of ker le 862046948fe4: P2 M Ground Theory Heights  Heights Kleiman KHCech SES finite of ker le 862046948fe4
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES finite of ker le 862046948fe4 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES finite of ker le 862046948fe4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L16-L35

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_of_ker_le_862046948fe4 {S : Type} [CommRing S] [IsNoetherianRing S] {X E Y : Type*} [AddCommGroup X] [Module S X]
    [AddCommGroup E] [Module S E] [AddCommGroup Y] [Module S Y] [Module.Finite S Y]
    (π : E →ₗ[S] X) (hπ : Function.Surjective π) (ε : E →ₗ[S] Y) (A : Submodule S X) (hA : A.FG)
    (hk : ∀ e, ε e = 0 → π e ∈ A) : Module.Finite S X := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«finite_of_ker_le» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_of_ker_le_862046948fe4
