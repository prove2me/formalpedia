-- Prove2me | Theorems.hex_96.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RiemannLimit_GramChange_gram_eq__29fc7bfca433
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_RiemannLimit_GramChange_gram_eq__29fc7bfca433
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:05.648894+00:00
-- url     : https://prove2.me/theorems/96e7d164-ee8f-5412-bd77-3fd9c8b8a3bd
-- title:
--   P2 M Global Theory Companion Theory Ar Riemann Limit Gram Change gram eq  29fc7bfca433: P2 M Global Theory Companion Theory Ar Riemann Limit Gram Change gram eq  29fc7bfca433
-- statement:
--   The P2 M Global Theory Companion Theory Ar Riemann Limit Gram Change gram eq  29fc7bfca433 construction uses the P2 M Global Theory Companion Theory Ar Riemann Limit Gram Change gram eq  29fc7bfca433 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramDetMulNormSqDet.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramDetMulNormSqDet.lean#L15-L24

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_61.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetMulNormSqDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.RiemannLimit.GramChange

theorem P2M_GlobalTheory_CompanionTheory_Ar_RiemannLimit_GramChange_gram_eq__29fc7bfca433 {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
    (R : RiemLat E g Λ) {m : ℕ} (u : Fin m → Fin g → ℂ) :
    R.gram u = (Matrix.of u).map (starRingEnd ℂ) * R.Hmᵀ * (Matrix.of u)ᵀ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«RiemannLimit».«GramChange».«gram_eq'» := P2M_GlobalTheory_CompanionTheory_Ar_RiemannLimit_GramChange_gram_eq__29fc7bfca433
