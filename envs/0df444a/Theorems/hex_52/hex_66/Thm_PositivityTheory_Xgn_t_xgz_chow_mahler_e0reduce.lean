-- Prove2me | Theorems.hex_52.hex_66.Thm_PositivityTheory_Xgn_t_xgz_chow_mahler_e0reduce
-- name    : PositivityTheory.Xgn.t_xgz_chow_mahler_e0reduce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:09:43.161511+00:00
-- url     : https://prove2.me/theorems/52660922-8387-5264-9a49-7eca1211108e
-- title:
--   Xgn: t xgz chow mahler e0reduce
-- statement:
--   The Xgn construction uses the t xgz chow mahler e0reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TXgzChowMahlerE0reduce.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TXgzChowMahlerE0reduce.lean#L9-L37

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_75.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibreCountRotationInvariantStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
import Definitions.hex_3a.hex_f5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TXgzChowMahlerE0reduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal

theorem PositivityTheory.Xgn.t_xgz_chow_mahler_e0reduce : ∀ (n e : ℕ) (S : Set (EuclideanSpace ℂ (Fin n))), IsScaleStable S → IsSigmaCompact S →
  ∀ T : ℝ≥0∞ → ℝ≥0∞, Measurable T →
    ∫⁻ π : Fin (e + 1) → Fin n → ℂ, matGauss π *
        ∫⁻ w in (Metric.ball (0 : EuclideanSpace ℂ (Fin (e + 1))) 1), T (cntOver S π w) =
      volume (Metric.ball (0 : EuclideanSpace ℂ (Fin (e + 1))) 1) *
        ∫⁻ π : Fin (e + 1) → Fin n → ℂ, matGauss π * T (cntOver S π (firstCoordVec (e + 1))) := by sorry
