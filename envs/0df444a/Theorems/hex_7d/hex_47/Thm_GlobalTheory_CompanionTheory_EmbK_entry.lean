-- Prove2me | Theorems.hex_7d.hex_47.Thm_GlobalTheory_CompanionTheory_EmbK_entry
-- name    : GlobalTheory.CompanionTheory.EmbK.entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:44:06.476305+00:00
-- url     : https://prove2.me/theorems/7d470b56-529a-5af1-8a2e-0e673fa17422
-- title:
--   Emb K: entry
-- statement:
--   The Emb K construction uses the entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixApplyInrInr.lean#L37-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixApplyInrInr.lean#L37-L71

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_46.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobiMapsExist
import Definitions.hex_72.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLatticeStabilizerIffScaledFrameConj
import Definitions.hex_b6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixApplyInrInr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EmbK
open GlobalTheory.CompanionTheory.JacobiMaps
variable {R : Type} [CommRing R] {n r t : ℕ}

theorem GlobalTheory.CompanionTheory.EmbK.entry (hn : r + t = n) (a b c d : Matrix (Fin t) (Fin t) R) (i j : Fin (n + n)) :
    blk4 (bl hn 1 0 0 a) (bl hn 0 0 0 b) (bl hn 0 0 0 c) (bl hn 1 0 0 d) i j = (1 : Matrix (Fin (n + n)) (Fin (n + n)) R) i j ∨
    ∃ i' j', blk4 (bl hn 1 0 0 a) (bl hn 0 0 0 b) (bl hn 0 0 0 c) (bl hn 1 0 0 d) i j = blk4 a b c d i' j' ∧
      (1 : Matrix (Fin (t + t)) (Fin (t + t)) R) i' j' = (1 : Matrix (Fin (n + n)) (Fin (n + n)) R) i j := by sorry
