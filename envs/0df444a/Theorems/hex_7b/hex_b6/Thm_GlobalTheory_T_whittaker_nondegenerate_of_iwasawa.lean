-- Prove2me | Theorems.hex_7b.hex_b6.Thm_GlobalTheory_T_whittaker_nondegenerate_of_iwasawa
-- name    : GlobalTheory.T.whittaker_nondegenerate_of_iwasawa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T15:42:15.122599+00:00
-- url     : https://prove2.me/theorems/7bb64e60-02be-50e1-8bf9-d2bf7f44508a
-- title:
--   T: whittaker nondegenerate of iwasawa
-- statement:
--   The T construction uses the whittaker nondegenerate of iwasawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNondegenerateOfIwasawaStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNondegenerateOfIwasawaStatement.lean#L17-L18

import Mathlib
import Definitions.hex_cd.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNondegenerateOfIwasawa
import Definitions.hex_3f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKA
import Definitions.hex_8c.hex_6e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_WhitNDgOfLocalOfSteps
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_35.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNondegenerateOfIwasawaStatement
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.whittaker_nondegenerate_of_iwasawa : GlobalTheory.CompanionTheory.IwaAd.WhitKA → PositivityTheory.PfSWUS.WhitNDg := by sorry
