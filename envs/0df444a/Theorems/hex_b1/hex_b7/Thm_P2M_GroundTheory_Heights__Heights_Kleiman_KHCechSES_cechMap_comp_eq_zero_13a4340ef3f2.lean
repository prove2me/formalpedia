-- Prove2me | Theorems.hex_b1.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_comp_eq_zero_13a4340ef3f2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_comp_eq_zero_13a4340ef3f2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:27.923772+00:00
-- url     : https://prove2.me/theorems/b1b7c590-980c-5600-a8ef-a8ae3312796d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map comp eq zero 13a4340ef3f2: P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map comp eq zero 13a4340ef3f2
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map comp eq zero 13a4340ef3f2 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map comp eq zero 13a4340ef3f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L131-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L131-L140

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
variable {M' M M'' : Type} [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
  [IsScalarTower S (MRingOver S ι) M'] [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup M''] [Module (MRingOver S ι) M''] [Module S M'']
  [IsScalarTower S (MRingOver S ι) M'']
  {𝓜' : (K → ℤ) → Submodule S M'} {𝓜 : (K → ℤ) → Submodule S M} {𝓜'' : (K → ℤ) → Submodule S M''}
  {g : M' →ₗ[MRingOver S ι] M} {h : M →ₗ[MRingOver S ι] M''}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_comp_eq_zero_13a4340ef3f2 (hex : LinearMap.range g = LinearMap.ker h) (n : ℕ) (x : KH.CechC S ι M' n) :
    KH.cechMap S ι h n (KH.cechMap S ι g n x) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«cechMap_comp_eq_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_comp_eq_zero_13a4340ef3f2
