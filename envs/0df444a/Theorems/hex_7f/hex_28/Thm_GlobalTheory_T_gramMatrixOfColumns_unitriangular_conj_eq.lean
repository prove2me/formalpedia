-- Prove2me | Theorems.hex_7f.hex_28.Thm_GlobalTheory_T_gramMatrixOfColumns_unitriangular_conj_eq
-- name    : GlobalTheory.T.gramMatrixOfColumns_unitriangular_conj_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:26:09.522614+00:00
-- url     : https://prove2.me/theorems/7f2877dd-f0f2-5019-8df4-e987494f8f8e
-- title:
--   T: gram Matrix Of Columns unitriangular conj eq
-- statement:
--   The T construction uses the gram Matrix Of Columns unitriangular conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GramMatrixOfColumnsUnitriangularConjEqStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GramMatrixOfColumnsUnitriangularConjEqStatement.lean#L13-L14

import Mathlib
import Definitions.hex_ba.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramMatrixOfColumnsUnitriangularConjEq
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_83.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramMatrixOfColumnsUnitriangularConjEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gramMatrixOfColumns_unitriangular_conj_eq : ∀ (D : D7) (W : HSp D) (ρ : ℕ) (x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E), IsBase W x₀ → ∀ u : Matrix (Fin ρ) (Fin ρ) D.host.E, (∀ i, u i i = 1) → (∀ i k, k < i → u i k = 0) → uᴴ * gramQ W x₀ * u = gramQ W x₀ := by sorry
