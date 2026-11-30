-- Prove2me | Theorems.hex_b3.hex_91.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GramMatrixBlocks_bddAbove_witt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GramMatrixBlocks.bddAbove_witt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:16:51.858965+00:00
-- url     : https://prove2.me/theorems/b391e62d-ad30-56fd-bce1-c508cf2d606e
-- title:
--   Gram Matrix Blocks: bdd Above witt
-- statement:
--   The Gram Matrix Blocks construction uses the bdd Above witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/GramMatrixAdjoint.lean#L174-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/GramMatrixAdjoint.lean#L174-L177

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_29.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ModerateGrowthSchwartz
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_GramMatrixAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GramMatrixBlocks
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open scoped TensorProduct NNReal Matrix ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
variable (D)
variable {D}

theorem GlobalTheory.IndefiniteRowSideFullHecke.GramMatrixBlocks.bddAbove_witt {m : ℕ} (T : Matrix (Fin m) (Fin m) D.host.E) :
    BddAbove {r | ∃ W : Submodule D.host.E (Fin m → D.host.E),
      (∀ x ∈ W, ∀ y ∈ W, hE D.sp.cm.sig T x y = 0) ∧ Module.finrank D.host.E W = r} := by sorry
