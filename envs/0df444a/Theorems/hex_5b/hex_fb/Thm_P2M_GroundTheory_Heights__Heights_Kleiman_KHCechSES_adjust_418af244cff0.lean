-- Prove2me | Theorems.hex_5b.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_adjust_418af244cff0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_adjust_418af244cff0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:29:49.131655+00:00
-- url     : https://prove2.me/theorems/5bfbb9d2-e6d5-5d81-963b-ae56e2159311
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES adjust 418af244cff0: P2 M Ground Theory Heights  Heights Kleiman KHCech SES adjust 418af244cff0
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES adjust 418af244cff0 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES adjust 418af244cff0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L225-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L225-L234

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_adjust_418af244cff0 (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g)
    (hex : LinearMap.range g = LinearMap.ker h) {c : K → ℤ} {n : ℕ} {y : KH.CechC S ι M n}
    (hy : y ∈ KH.cechCc ι 𝓜 c n) {w : KH.CechC S ι M' (n + 1)}
    (hyw : KH.cechD S ι M n y = KH.cechMap S ι g (n + 1) w) {v : KH.CechC S ι M' n}
    (hv : v ∈ KH.cechCc ι 𝓜' c n) (hvw : KH.cechD S ι M' n v = w) :
    y - KH.cechMap S ι g n v ∈ KH.cechZc ι 𝓜 c n ∧
      KH.cechMap S ι h n (y - KH.cechMap S ι g n v) = KH.cechMap S ι h n y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«adjust» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_adjust_418af244cff0
