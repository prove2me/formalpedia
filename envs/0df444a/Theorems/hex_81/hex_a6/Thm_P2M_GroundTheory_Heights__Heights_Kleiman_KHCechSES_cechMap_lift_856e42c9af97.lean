-- Prove2me | Theorems.hex_81.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_lift_856e42c9af97
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_lift_856e42c9af97
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:28.447179+00:00
-- url     : https://prove2.me/theorems/81a61b6e-20be-5f66-b3ca-145e57afb350
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map lift 856e42c9af97: P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map lift 856e42c9af97
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map lift 856e42c9af97 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map lift 856e42c9af97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L77-L84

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
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N]
  [IsScalarTower S (MRingOver S ι) N]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_lift_856e42c9af97 {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N}
    (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓝 : KH.IsMGraded S ι 𝓝) {f : M →ₗ[MRingOver S ι] N}
    (hf : KH.IsMGradedMap S ι 𝓜 𝓝 f) (hs : Function.Surjective f) {c : K → ℤ} {n : ℕ}
    {x : KH.CechC S ι N n} (hx : x ∈ KH.cechCc ι 𝓝 c n) :
    ∃ y ∈ KH.cechCc ι 𝓜 c n, KH.cechMap S ι f n y = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«cechMap_lift» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_lift_856e42c9af97
