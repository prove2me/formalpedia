-- Prove2me | Theorems.hex_82.hex_47.Thm_P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_stdH_apply__26edddcaf176
-- name    : P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_stdH_apply__26edddcaf176
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:02:51.246467+00:00
-- url     : https://prove2.me/theorems/8247c48f-1578-5349-ab67-714e0b2fb743
-- title:
--   P2 M Formalism L2 Th1 GD Gram Frame Lattice Lemmas std H apply  26edddcaf176: P2 M Formalism L2 Th1 GD Gram Frame Lattice Lemmas std H apply  26edddcaf176
-- statement:
--   The P2 M Formalism L2 Th1 GD Gram Frame Lattice Lemmas std H apply  26edddcaf176 construction uses the P2 M Formalism L2 Th1 GD Gram Frame Lattice Lemmas std H apply  26edddcaf176 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MatrixFormDiagBlocksBlockEmbed.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MatrixFormDiagBlocksBlockEmbed.lean#L31-L39

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_05.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_QuadraticSemicharactersOfProductThetaMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom slice)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le normZ_one)
open Formalism.L2.Th1.GD.GramFrameLatticeLemmas

theorem P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_stdH_apply__26edddcaf176 (L : PeriodPair) {n : Type} [Fintype n] [DecidableEq n] (z w : n → ℂ) :
    stdH L n z w = ((Formalism.L2.Th1.F.area L : ℝ) : ℂ)⁻¹ * ∑ i, z i * conj (w i) := by sorry

alias «Formalism».«L2».«Th1».«GD».«GramFrameLatticeLemmas».«stdH_apply'» := P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_stdH_apply__26edddcaf176
