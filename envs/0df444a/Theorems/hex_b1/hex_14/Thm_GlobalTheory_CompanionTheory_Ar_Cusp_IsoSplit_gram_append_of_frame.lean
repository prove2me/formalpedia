-- Prove2me | Theorems.hex_b1.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_gram_append_of_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit.gram_append_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:24:22.326283+00:00
-- url     : https://prove2.me/theorems/b1148e08-0d14-59bc-bb7e-a1df784caca0
-- title:
--   Iso Split: gram append of frame
-- statement:
--   The Iso Split construction uses the gram append of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenComponentSpanRelIndexCriterion.lean#L71-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenComponentSpanRelIndexCriterion.lean#L71-L108

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_38.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomialStatement
import Definitions.hex_bd.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentSpanRelIndexCriterion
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit.gram_append_of_frame {r k : ℕ} (f : Fin r → Fin g → ℂ) (q p' : Fin k → Fin g → ℂ)
    (l : Matrix (Fin k) (Fin r) ℂ) (M : Matrix (Fin k) (Fin k) ℂ)
    (hq : ∀ c, q c = p' c + ∑ b, l c b • f b) (ho : ∀ c a, R.ip (f a) (p' c) = 0)
    (hM : ∀ c c', R.ip (p' c) (q c') = M c c') :
    (R.gram (Fin.append f q)).det = (R.gram f).det * M.det := by sorry
