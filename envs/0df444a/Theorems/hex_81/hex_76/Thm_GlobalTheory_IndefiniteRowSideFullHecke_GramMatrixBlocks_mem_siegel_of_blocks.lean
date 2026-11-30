-- Prove2me | Theorems.hex_81.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GramMatrixBlocks_mem_siegel_of_blocks
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GramMatrixBlocks.mem_siegel_of_blocks
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:16:52.161827+00:00
-- url     : https://prove2.me/theorems/81765eb1-dac3-5a59-acf7-9048fd94a2df
-- title:
--   Gram Matrix Blocks: mem siegel of blocks
-- statement:
--   The Gram Matrix Blocks construction uses the mem siegel of blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/GramMatrixAdjoint.lean#L182-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/GramMatrixAdjoint.lean#L182-L189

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.GramMatrixBlocks.mem_siegel_of_blocks {n : ℕ} {g : GG D n} {a b d : Mx D n n} (h : mat g = blocks a b 0 d) : g ∈ siegel D n := by sorry
