-- Prove2me | Theorems.hex_83.hex_26.Thm_GlobalTheory_T_absDet_unipotent_radical_eq_one
-- name    : GlobalTheory.T.absDet_unipotent_radical_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T03:04:30.714804+00:00
-- url     : https://prove2.me/theorems/8326614a-de3c-5847-88c9-138a1658af12
-- title:
--   T: abs Det unipotent radical eq one
-- statement:
--   The T construction uses the abs Det unipotent radical eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsDetUnipotentRadicalEqOneStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsDetUnipotentRadicalEqOneStatement.lean#L11-L12

import Mathlib
import Definitions.hex_dd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsDetUnipotentRadicalEqOne
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_83.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsDetUnipotentRadicalEqOneStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absDet_unipotent_radical_eq_one : ∀ (D : D7) (B W : HSp D) (t : ℕ) (d : HypDec B W t), ∀ n ∈ radN d, GlobalTheory.RegSW.absDet d n = 1 := by sorry
