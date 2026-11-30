-- Prove2me | Theorems.hex_c8.hex_a2.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_bb_eq
-- name    : Formalism.L2.Th1.GD.GramDeterminantPositive.bb_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:44:34.095125+00:00
-- url     : https://prove2.me/theorems/c8a2ea2f-172d-50b5-8e98-c0007104e5ba
-- title:
--   Gram Determinant Positive: bb eq
-- statement:
--   The Gram Determinant Positive construction uses the bb eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenCompatOf.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenCompatOf.lean#L52-L71

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le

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
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le)
open Formalism.L2.Th1.GD.GramDeterminantPositive
open GramFrameLatticeLemmas

theorem Formalism.L2.Th1.GD.GramDeterminantPositive.bb_eq {K : Type} [Field K] {J Wt : Type} [Fintype J] [Fintype Wt] (W q : J → J → K) (D : Wt → J → K) (θ : K)
    (hQ : ∀ j k, ∑ w, D w j * D w k = W j k + θ * q j k) (X Y : J → K) :
    ∑ j, ∑ k, X j * W j k * Y k =
      ∑ w, (∑ j, X j * D w j) * (∑ k, Y k * D w k) - θ * ∑ j, ∑ k, X j * q j k * Y k := by sorry
