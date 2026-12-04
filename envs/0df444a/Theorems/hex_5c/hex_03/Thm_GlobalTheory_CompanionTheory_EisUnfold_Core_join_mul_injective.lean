-- Prove2me | Theorems.hex_5c.hex_03.Thm_GlobalTheory_CompanionTheory_EisUnfold_Core_join_mul_injective
-- name    : GlobalTheory.CompanionTheory.EisUnfold.Core.join_mul_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:49:05.71032+00:00
-- url     : https://prove2.me/theorems/5c039893-5427-542a-87f8-89775d976cf5
-- title:
--   Core: join mul injective
-- statement:
--   The Core construction uses the join mul injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCoefficientBlockUnfolding.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCoefficientBlockUnfolding.lean#L68-L76

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_27.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterIntegralOrthogonalityStatement
import Definitions.hex_2c.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodizationIntegralUnfoldingStatement
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCoefficientBlockUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.CompanionTheory.EisUnfold.Core
variable {D : D7}

theorem GlobalTheory.CompanionTheory.EisUnfold.Core.join_mul_injective {m r s : ℕ} {a : Matrix (Fin (r + s)) (Fin (r + s)) D.host.E} (ha : IsUnit a.det) :
    Function.Injective fun pq : Matrix (Fin m) (Fin r) D.host.E × Matrix (Fin m) (Fin s) D.host.E =>
      colJoin pq.1 pq.2 * a := by sorry
