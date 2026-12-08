-- Prove2me | Theorems.hex_b3.hex_f6.Thm_GlobalTheory_T_unipotent_radical_stabilizer_property
-- name    : GlobalTheory.T.unipotent_radical_stabilizer_property
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:56:08.851681+00:00
-- url     : https://prove2.me/theorems/b3f6c5dc-73dc-5db2-a97b-7694095cb7c6
-- title:
--   T: unipotent radical stabilizer property
-- statement:
--   The T construction uses the unipotent radical stabilizer property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalStabilizerPropertyStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalStabilizerPropertyStatement.lean#L11-L12

import Mathlib
import Definitions.hex_e7.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalStabilizerProperty
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_25.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalStabilizerPropertyStatement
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

theorem GlobalTheory.T.unipotent_radical_stabilizer_property : ∀ (D : D7) (B W : HSp D) (t : ℕ) (d : HypDec B W t), IsClosed (levM d : Set (GlobalTheory.RegSW.stab d)) := by sorry
