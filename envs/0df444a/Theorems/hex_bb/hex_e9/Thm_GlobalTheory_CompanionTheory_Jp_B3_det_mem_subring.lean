-- Prove2me | Theorems.hex_bb.hex_e9.Thm_GlobalTheory_CompanionTheory_Jp_B3_det_mem_subring
-- name    : GlobalTheory.CompanionTheory.Jp.B3.det_mem_subring
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:45:44.253466+00:00
-- url     : https://prove2.me/theorems/bbe93a22-fc91-5f1c-9dd8-25c3774db558
-- title:
--   B3: det mem subring
-- statement:
--   The B3 construction uses the det mem subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetUpperTriangularBlock.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetUpperTriangularBlock.lean#L121-L124

import Mathlib
import Definitions.hex_d4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionEigenfunctionMaximalCompact
import Definitions.hex_b0.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetUpperTriangularBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.B3
variable {D : D7} {n : ℕ} {v : Pl D}

theorem GlobalTheory.CompanionTheory.Jp.B3.det_mem_subring {R : Type} [CommRing R] (S : Subring R) {m : ℕ} {M : Matrix (Fin m) (Fin m) R}
    (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by sorry
