-- Prove2me | Theorems.hex_8c.hex_c9.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_int_mom
-- name    : GlobalTheory.CompanionTheory.ThTot.EucT.int_mom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:19:15.289593+00:00
-- url     : https://prove2.me/theorems/8cc90bdc-c31e-5299-ae13-660f17fb1c01
-- title:
--   Euc T: int mom
-- statement:
--   The Euc T construction uses the int mom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean#L53-L66

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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

theorem GlobalTheory.CompanionTheory.ThTot.EucT.int_mom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (lam : Measure Z) [lam.IsAddHaarMeasure]
    (f : Z → E) (hf : Continuous f) (K a : ℝ) (ha : 0 < a) (hK : 0 ≤ K)
    (hb : ∀ z, ‖f z‖ ≤ K * Real.exp (-a * ‖z‖ ^ 2)) (ℓ : Z →L[ℝ] ℝ) (n : ℕ) :
    Integrable (fun z => (ℓ z) ^ n • f z) lam := by sorry
