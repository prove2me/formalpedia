-- Prove2me | Theorems.hex_ab.hex_2b.Thm_GlobalTheory_CompanionTheory_WcSplit_rW_upper
-- name    : GlobalTheory.CompanionTheory.WcSplit.rW_upper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:11.732833+00:00
-- url     : https://prove2.me/theorems/ab2bde65-e1f8-53d1-9103-0ef06293f5ed
-- title:
--   Wc Split: r W upper
-- statement:
--   The Wc Split construction uses the r W upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerEqGodementLocal.lean#L103-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerEqGodementLocal.lean#L103-L137

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_f1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerEqGodementLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WcSplit.rW_upper {χ : AddChar F Circle} (hχ : IsStd χ) {Φ : F × F → ℂ}
    (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) {α β δ : F} (hα : α ≠ 0) (hδ : δ ≠ 0) (u : Fˣ) :
    GL2LocalData.rW χ GL2LocalData.swapE ((selfDualMeasure χ).prod (selfDualMeasure χ)) 1 (α / (α * δ)) β (0 / (α * δ)) δ
                 (fun x => Φ (x * (α * δ, 1))) ((u : F), ((u⁻¹ : Fˣ) : F)) =
      mp u 1 * ∫ x, phiW χ Φ ![u * α, u * β + u * x * δ] * (χ (-x) : ℂ) ∂selfDualMeasure χ := by sorry
