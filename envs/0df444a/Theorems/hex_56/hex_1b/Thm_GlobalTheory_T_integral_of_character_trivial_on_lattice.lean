-- Prove2me | Theorems.hex_56.hex_1b.Thm_GlobalTheory_T_integral_of_character_trivial_on_lattice
-- name    : GlobalTheory.T.integral_of_character_trivial_on_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:03:50.796289+00:00
-- url     : https://prove2.me/theorems/561bedde-4a74-530b-9fd1-be1b50d27096
-- title:
--   T: integral of character trivial on lattice
-- statement:
--   The T construction uses the integral of character trivial on lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOfCharacterTrivialOnLatticeStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOfCharacterTrivialOnLatticeStatement.lean#L14-L15

import Mathlib
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfCharacterTrivialOnLattice
import Definitions.hex_aa.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KvFintype
import Definitions.hex_fa.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfCharacterTrivialOnLatticeStatement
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.Jp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_of_character_trivial_on_lattice : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (v : Pl D), GoodPsi D ψ v → ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) (Fv D.host.F v)), (∀ X : Matrix (Fin n) (Fin n) (Fv D.host.F v), (∀ i j, X i j ∈ v.adicCompletionIntegers D.host.F) → psiV D.host.F ψ v (Matrix.trace (X * T)) = 1) → ∀ i j, T i j ∈ v.adicCompletionIntegers D.host.F := by sorry
