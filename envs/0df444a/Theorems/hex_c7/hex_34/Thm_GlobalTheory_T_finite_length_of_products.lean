-- Prove2me | Theorems.hex_c7.hex_34.Thm_GlobalTheory_T_finite_length_of_products
-- name    : GlobalTheory.T.finite_length_of_products
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:40:58.63112+00:00
-- url     : https://prove2.me/theorems/c734241b-d7c7-5f41-a34e-16ce6f2aa062
-- title:
--   T: finite length of products
-- statement:
--   The T construction uses the finite length of products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthOfProductsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthOfProductsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_87.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfProducts
import Definitions.hex_69.hex_77.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfNonNil
import Definitions.hex_38.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfProductsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_length_of_products : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ι : Type) [Fintype ι] [DecidableEq ι], ProdFinLen F ι := by sorry
