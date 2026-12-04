-- Prove2me | Theorems.hex_63.hex_4d.Thm_GlobalTheory_BlockPoly_prod_rename_monomial
-- name    : GlobalTheory.BlockPoly.prod_rename_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:02:31.504754+00:00
-- url     : https://prove2.me/theorems/634da855-b1fd-5bff-b3a4-34d97a5fdb13
-- title:
--   Block Poly: prod rename monomial
-- statement:
--   The Block Poly construction uses the prod rename monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPiTensorMvPolynomialEquivBlocks.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPiTensorMvPolynomialEquivBlocks.lean#L35-L38

import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPiTensorMvPolynomialEquivBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.BlockPoly
variable (ι σ : Type) [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.BlockPoly.prod_rename_monomial (d : ι → σ →₀ ℕ) :
    ∏ τ, rename (Prod.mk τ) (monomial (d τ) (1 : ℂ)) = monomial (expEquiv ι σ d) 1 := by sorry
