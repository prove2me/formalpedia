-- Prove2me | Theorems.hex_75.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_cellRes_mem_locPart_ad88c1adca93
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_cellRes_mem_locPart_ad88c1adca93
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:34.044441+00:00
-- url     : https://prove2.me/theorems/75215a48-6a61-5a0f-a561-6f87f68b286c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DDeg cell Res mem loc Part ad88c1adca93: P2 M Ground Theory Heights  Heights Kleiman KHCech DDeg cell Res mem loc Part ad88c1adca93
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DDeg cell Res mem loc Part ad88c1adca93 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DDeg cell Res mem loc Part ad88c1adca93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDDeg.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDDeg.lean#L14-L26

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_af.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDDeg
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDDeg
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_cellRes_mem_locPart_ad88c1adca93 {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
    [IsScalarTower S (MRingOver S ι) M] {𝓜 : (K → ℤ) → Submodule S M} {c : K → ℤ}
    {J I : ∀ k, Finset (ι k)} (h : KH.cellMon S J ≤ KH.cellMon S I) {x : LocalizedModule (KH.cellMon S J) M}
    (hx : x ∈ KH.locPart ι 𝓜 (KH.cellMon S J) c) :
    KH.cellRes S M J I x ∈ KH.locPart ι 𝓜 (KH.cellMon S I) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDDeg».«cellRes_mem_locPart» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_cellRes_mem_locPart_ad88c1adca93
