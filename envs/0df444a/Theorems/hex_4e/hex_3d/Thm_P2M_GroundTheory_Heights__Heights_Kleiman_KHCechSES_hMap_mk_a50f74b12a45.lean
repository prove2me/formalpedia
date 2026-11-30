-- Prove2me | Theorems.hex_4e.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_hMap_mk_a50f74b12a45
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_hMap_mk_a50f74b12a45
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:29:30.749974+00:00
-- url     : https://prove2.me/theorems/4e3da4a7-0d73-54a5-9f62-cce138ad849b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES h Map mk a50f74b12a45: P2 M Ground Theory Heights  Heights Kleiman KHCech SES h Map mk a50f74b12a45
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES h Map mk a50f74b12a45 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES h Map mk a50f74b12a45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L116-L118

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_hMap_mk_a50f74b12a45 {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N} (f : M →ₗ[MRingOver S ι] N)
    (hf : KH.IsMGradedMap S ι 𝓜 𝓝 f) (c : K → ℤ) (n : ℕ) (z : KH.cechZc ι 𝓜 c n) :
    hMap f hf c n (Submodule.Quotient.mk z) = Submodule.Quotient.mk (zMap f hf c n z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«hMap_mk» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_hMap_mk_a50f74b12a45
