-- Prove2me | Theorems.hex_7d.hex_e1.Thm_Formalism_L2_AlgTh_LinearSubstitutionJets_linSub_scl
-- name    : Formalism.L2.AlgTh.LinearSubstitutionJets.linSub_scl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:22:33.766201+00:00
-- url     : https://prove2.me/theorems/7de13bab-92a3-5662-abff-7254d8471650
-- title:
--   Linear Substitution Jets: lin Sub scl
-- statement:
--   The Linear Substitution Jets construction uses the lin Sub scl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/JetsInOfOneVariable.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/JetsInOfOneVariable.lean#L28-L36

import Definitions.hex_96.hex_a6.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementA
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_3d.hex_39.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_JetsInOfOneVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.G (linSub JetsIn JetsIn1)
open Formalism.DworkPowerSeriesWeights (JetsIntegral mfact)
open Formalism.InvariantFactorPaths.G7 (at1)
open Formalism.L2.AlgTh.LinearSubstitutionJets

theorem Formalism.L2.AlgTh.LinearSubstitutionJets.linSub_scl {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] (c : K)
    (f : MvPowerSeries n K) :
    linSub (scl n c) f = MvPowerSeries.rescale (fun _ => c) f := by sorry
