-- Prove2me | Theorems.hex_4f.hex_ec.Thm_GlobalTheory_CompanionTheory_FcSmooth_Rd_sq_sub
-- name    : GlobalTheory.CompanionTheory.FcSmooth.Rd_sq_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:01:55.918192+00:00
-- url     : https://prove2.me/theorems/4fece786-2a71-5fc8-a9ed-22c02a89b6c0
-- title:
--   Fc Smooth: Rd sq sub
-- statement:
--   The Fc Smooth construction uses the Rd sq sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaplacianCasimirRelation.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaplacianCasimirRelation.lean#L34-L40

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_42.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdSkewEqConst
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBound
import Definitions.hex_d7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianCasimirRelation
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_d0.Thm_GlobalTheory_CompanionTheory_WaveSpd_OmDec_Rd_sq_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcSmooth
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.FcSmooth.Rd_sq_sub (X X' : Mat n) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n} (hg : g ∈ GLs n) :
    Rd (X - X') (Rd (X - X') f) g =
      Rd X (Rd X f) g - Rd X (Rd X' f) g - (Rd X' (Rd X f) g - Rd X' (Rd X' f) g) := by sorry
