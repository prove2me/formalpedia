-- Prove2me | Theorems.hex_8b.hex_3d.Thm_P2M_GlobalTheory_CharPair_SecondBlockS_pair_symm__f47a5b0ca239
-- name    : P2M_GlobalTheory_CharPair_SecondBlockS_pair_symm__f47a5b0ca239
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:55:07.582306+00:00
-- url     : https://prove2.me/theorems/8b3dbcce-d748-5e45-906b-a2e6b590561a
-- title:
--   P2 M Global Theory Char Pair Second Block S pair symm  f47a5b0ca239: P2 M Global Theory Char Pair Second Block S pair symm  f47a5b0ca239
-- statement:
--   The P2 M Global Theory Char Pair Second Block S pair symm  f47a5b0ca239 construction uses the P2 M Global Theory Char Pair Second Block S pair symm  f47a5b0ca239 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L12-L23

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_be.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_DetDer
import Definitions.hex_8b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.DefLift.BilFischer
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.SecondBlockS

theorem P2M_GlobalTheory_CharPair_SecondBlockS_pair_symm__f47a5b0ca239 {σ : Type} [Fintype σ] (f g : MvPolynomial σ ℂ) : pair f g = pair g f := by sorry

alias «GlobalTheory».«CharPair».«SecondBlockS».«pair_symm'» := P2M_GlobalTheory_CharPair_SecondBlockS_pair_symm__f47a5b0ca239
