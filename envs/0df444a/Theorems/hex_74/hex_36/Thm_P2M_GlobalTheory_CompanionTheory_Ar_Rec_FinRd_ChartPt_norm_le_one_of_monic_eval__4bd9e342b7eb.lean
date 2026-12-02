-- Prove2me | Theorems.hex_74.hex_36.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_ChartPt_norm_le_one_of_monic_eval__4bd9e342b7eb
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_ChartPt_norm_le_one_of_monic_eval__4bd9e342b7eb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:26.365784+00:00
-- url     : https://prove2.me/theorems/7436e37d-715a-5e52-9052-c3e9b4219fb5
-- title:
--   P2 M Global Theory Companion Theory Ar Rec Fin Rd Chart Pt norm le one of monic eval  4bd9e342b7eb: P2 M Global Theory Companion Theory Ar Rec Fin Rd Chart Pt norm le one of monic eval  4bd9e342b7eb
-- statement:
--   The P2 M Global Theory Companion Theory Ar Rec Fin Rd Chart Pt norm le one of monic eval  4bd9e342b7eb construction uses the P2 M Global Theory Companion Theory Ar Rec Fin Rd Chart Pt norm le one of monic eval  4bd9e342b7eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartLatticeSpecializationValue.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartLatticeSpecializationValue.lean#L11-L38

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_4e.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeSpecializationValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.ChartPt
open MvPolynomial

theorem P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_ChartPt_norm_le_one_of_monic_eval__4bd9e342b7eb {𝕜 : Type} [NormedField 𝕜] [IsUltrametricDist 𝕜] {R : Type} [CommRing R]
    (φ : R →+* 𝕜) (hφ : ∀ r, ‖φ r‖ ≤ 1) {f : Polynomial R} (hmon : f.Monic) {x : 𝕜}
    (hf : f.eval₂ φ x = 0) : ‖x‖ ≤ 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Rec».«FinRd».«ChartPt».«norm_le_one_of_monic_eval₂» := P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_ChartPt_norm_le_one_of_monic_eval__4bd9e342b7eb
