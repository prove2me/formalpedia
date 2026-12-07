-- Prove2me | Theorems.hex_cd.hex_aa.Thm_PositivityTheory_SiegelWeilFormula_Kdil_gf_real
-- name    : PositivityTheory.SiegelWeilFormula.Kdil.gf_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:11:58.292006+00:00
-- url     : https://prove2.me/theorems/cdaafe79-a4f7-560c-9fe2-a3b9f8b4014d
-- title:
--   Kdil: gf real
-- statement:
--   The Kdil construction uses the gf real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/WeightFactorEqAutomorphy.lean#L37-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/WeightFactorEqAutomorphy.lean#L37-L65

import Definitions.hex_df.hex_37.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocDerBig
import Definitions.hex_71.hex_ed.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocForm
import Definitions.hex_75.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SmulOneConj
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_fa.hex_48.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_WeightFactorEqAutomorphy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
open PositivityTheory.Rg.Sw.Glob (aC ptZ jC gC actZ jF IsSiegel gZf)
open Matrix
variable {n : ℕ}
open PositivityTheory.Rg.Sw.Glob.DRealH

theorem PositivityTheory.SiegelWeilFormula.Kdil.gf_real (e : ℤ) (p q : ℕ) (t : ℝ) {m : ℕ} (X : Fin n → ℝ) (a : ℝ → GR n)
    (ha : ∀ s, IsDil X s (a s)) (y : GR n) (s : ℝ) :
    Gf e p q t (m := m) X y s = fun u => F0 p q e (y * a s) *
      gZf (fun _ : Fin m => true) t (2 * Real.pi) (actZ (y * a s) (Complex.I • 1)) u := by sorry
