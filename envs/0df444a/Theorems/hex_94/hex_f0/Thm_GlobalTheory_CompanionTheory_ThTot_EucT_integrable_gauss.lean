-- Prove2me | Theorems.hex_94.hex_f0.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_integrable_gauss
-- name    : GlobalTheory.CompanionTheory.ThTot.EucT.integrable_gauss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:19:31.934156+00:00
-- url     : https://prove2.me/theorems/94f0c49c-786d-5f35-add7-c2f750721f14
-- title:
--   Euc T: integrable gauss
-- statement:
--   The Euc T construction uses the integrable gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean#L35-L43

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.EucT
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

theorem GlobalTheory.CompanionTheory.ThTot.EucT.integrable_gauss (lam : Measure Z) [lam.IsAddHaarMeasure] (a b : ℝ) (ha : 0 < a) :
    Integrable (fun z : Z => Real.exp (b * ‖z‖ - a * ‖z‖ ^ 2)) lam := by sorry
