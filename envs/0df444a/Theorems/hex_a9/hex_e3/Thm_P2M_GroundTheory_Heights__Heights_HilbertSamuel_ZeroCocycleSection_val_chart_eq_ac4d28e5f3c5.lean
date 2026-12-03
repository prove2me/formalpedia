-- Prove2me | Theorems.hex_a9.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_chart_eq_ac4d28e5f3c5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_chart_eq_ac4d28e5f3c5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:13:45.910932+00:00
-- url     : https://prove2.me/theorems/a9e3879f-d29b-560c-8d92-83337be5bbb4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section val chart eq ac4d28e5f3c5: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section val chart eq ac4d28e5f3c5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section val chart eq ac4d28e5f3c5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section val chart eq ac4d28e5f3c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L431-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L431-L460

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable {a : K → ℤ} {v : KH.CechC ℤ ι (MRing ι ⧸ idealOver y ℤ) 0}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_chart_eq_ac4d28e5f3c5 (hz : KH.cechD ℤ ι _ 0 v = 0)
    (hloc : ∀ J : KH.Cell K ι 0, v J ∈ KH.locPart ι (KH.quotPart ℤ (idealOver y ℤ)) (KH.cellMon ℤ J.1) a)
    {c d : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) {s t : Ω}
    (hs : IsRep y ℤ (KH.cellMon ℤ (chartCell c).1) (v (chartCell c)) c s a)
    (ht : IsRep y ℤ (KH.cellMon ℤ (chartCell d).1) (v (chartCell d)) d t a) : s = t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«val_chart_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_chart_eq_ac4d28e5f3c5
