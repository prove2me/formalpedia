-- Prove2me | Theorems.hex_64.hex_67.Thm_GlobalTheory_CompanionTheory_StdChart_stab_iff
-- name    : GlobalTheory.CompanionTheory.StdChart.stab_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:50:15.695757+00:00
-- url     : https://prove2.me/theorems/6467b8c4-c5f2-5fd1-b384-de12c95d6cef
-- title:
--   Std Chart: stab iff
-- statement:
--   The Std Chart construction uses the stab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L196-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L196-L220

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_42.hex_01.Thm_GlobalTheory_Member_AALev_stab_iff
import Theorems.hex_06.hex_4e.Thm_GlobalTheory_PlaceComp_StabLoc_stab_iff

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

theorem GlobalTheory.CompanionTheory.StdChart.stab_iff (g : GL (Fin (n + n)) (AE D)) :
    g ∈ Formalism.UG.stabGL (GlobalTheory.StdUnn.upperHalf D n) ↔
      rx g ∈ stab (AE D) (Sum.inl '' (Set.univ : Set (Fin n))) := by sorry
