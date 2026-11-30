-- Prove2me | Theorems.hex_8f.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_lift_f571db165c18
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_lift_f571db165c18
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:29:40.359799+00:00
-- url     : https://prove2.me/theorems/8fd40878-8da1-57b9-8c44-1d574712b1d1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES loc Part lift f571db165c18: P2 M Ground Theory Heights  Heights Kleiman KHCech SES loc Part lift f571db165c18
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES loc Part lift f571db165c18 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES loc Part lift f571db165c18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L68-L75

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_lift_f571db165c18 {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N}
    (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓝 : KH.IsMGraded S ι 𝓝) {f : M →ₗ[MRingOver S ι] N}
    (hf : KH.IsMGradedMap S ι 𝓜 𝓝 f) (hs : Function.Surjective f) {T : Submonoid (MRingOver S ι)} {c : K → ℤ}
    {x : LocalizedModule T N} (hx : x ∈ KH.locPart ι 𝓝 T c) :
    ∃ y ∈ KH.locPart ι 𝓜 T c, KHTheoremS.lmap T f y = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«locPart_lift» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_lift_f571db165c18
