-- Prove2me | Theorems.hex_56.hex_c4.Thm_P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_matH_apply__4cc6b17a1e6b
-- name    : P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_matH_apply__4cc6b17a1e6b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:57:38.457531+00:00
-- url     : https://prove2.me/theorems/56c4111a-2a4d-513f-a8ad-e387a6f7ff91
-- title:
--   P2 M Formalism L2 Th1 GD Gram Frame Lattice Lemmas mat H apply  4cc6b17a1e6b: P2 M Formalism L2 Th1 GD Gram Frame Lattice Lemmas mat H apply  4cc6b17a1e6b
-- statement:
--   The P2 M Formalism L2 Th1 GD Gram Frame Lattice Lemmas mat H apply  4cc6b17a1e6b construction uses the P2 M Formalism L2 Th1 GD Gram Frame Lattice Lemmas mat H apply  4cc6b17a1e6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MatrixFormDiagBlocksBlockEmbed.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MatrixFormDiagBlocksBlockEmbed.lean#L28-L29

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

theorem P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_matH_apply__4cc6b17a1e6b {n : Type} [Fintype n] (h : Matrix n n ℂ) (z w : n → ℂ) :
    matH h z w = ∑ i, ∑ j, z i * h i j * conj (w j) := by sorry

alias «Formalism».«L2».«Th1».«GD».«GramFrameLatticeLemmas».«matH_apply'» := P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_matH_apply__4cc6b17a1e6b
