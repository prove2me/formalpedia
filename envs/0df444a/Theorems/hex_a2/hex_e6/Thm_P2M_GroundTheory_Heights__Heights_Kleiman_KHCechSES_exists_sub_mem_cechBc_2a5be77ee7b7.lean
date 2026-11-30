-- Prove2me | Theorems.hex_a2.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_sub_mem_cechBc_2a5be77ee7b7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_sub_mem_cechBc_2a5be77ee7b7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:29:48.412694+00:00
-- url     : https://prove2.me/theorems/a2e6c86b-7306-56b0-aefb-3851c17fec92
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES exists sub mem cech Bc 2a5be77ee7b7: P2 M Ground Theory Heights  Heights Kleiman KHCech SES exists sub mem cech Bc 2a5be77ee7b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES exists sub mem cech Bc 2a5be77ee7b7 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES exists sub mem cech Bc 2a5be77ee7b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L191-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L191-L207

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_sub_mem_cechBc_2a5be77ee7b7 (hSq : KH.CechDSqStatement) (hDeg : KH.CechDDegStatement)
    (h𝓜' : KH.IsMGraded S ι 𝓜') (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓜'' : KH.IsMGraded S ι 𝓜'')
    (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g) (hh : KH.IsMGradedMap S ι 𝓜 𝓜'' h) (hinj : Function.Injective g)
    (hsurj : Function.Surjective h) (hex : LinearMap.range g = LinearMap.ker h) {c : K → ℤ} {n : ℕ}
    {z : KH.CechC S ι M n} (hz : z ∈ KH.cechZc ι 𝓜 c n) (hzb : KH.cechMap S ι h n z ∈ KH.cechBc ι 𝓜'' c n) :
    ∃ z' ∈ KH.cechZc ι 𝓜' c n, z - KH.cechMap S ι g n z' ∈ KH.cechBc ι 𝓜 c n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«exists_sub_mem_cechBc» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_sub_mem_cechBc_2a5be77ee7b7
