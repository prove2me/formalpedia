-- Prove2me | Theorems.hex_94.hex_4d.Thm_GlobalTheory_T_commute_polynomial_of_mem_centralizer
-- name    : GlobalTheory.T.commute_polynomial_of_mem_centralizer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:25:31.081319+00:00
-- url     : https://prove2.me/theorems/944d7e04-9b4e-5f34-95e0-af33f05db5ee
-- title:
--   T: commute polynomial of mem centralizer
-- statement:
--   The T construction uses the commute polynomial of mem centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutePolynomialOfMemCentralizerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutePolynomialOfMemCentralizerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d8.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutePolynomialOfMemCentralizer
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_94.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutePolynomialOfMemCentralizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.commute_polynomial_of_mem_centralizer : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : GL (Fin n) E) (t : GA E n), t ∈ adCent d → ∀ e : Matrix (Fin n) (Fin n) E, IsPol (nrm d).val e → t.val * rm e = rm e * t.val := by sorry
