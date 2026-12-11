-- Prove2me | Theorems.hex_9c.hex_f5.Thm_GlobalTheory_CompanionTheory_StdChart_mem_P
-- name    : GlobalTheory.CompanionTheory.StdChart.mem_P
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:48:37.725757+00:00
-- url     : https://prove2.me/theorems/9cf5b08d-cd97-5df4-96ff-b97b342e98c7
-- title:
--   Std Chart: mem P
-- statement:
--   The Std Chart construction uses the mem P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L222-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L222-L224

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
variable (D : D7) {n : ℕ} (χ : (AE D)ˣ →* Circle)

theorem GlobalTheory.CompanionTheory.StdChart.mem_P (g : GlobalTheory.StdUnn.G D n) :
    g ∈ GlobalTheory.StdUnn.P D n ↔ Psi D χ n g ∈ (adCM D.sp.cm.sig χ).uQ (-1) (Set.univ : Set (Fin n)) := by sorry
