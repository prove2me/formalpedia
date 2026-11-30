-- Prove2me | Theorems.hex_bf.hex_c5.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qa_brk_Phi
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qa_brk_Phi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T10:54:54.777533+00:00
-- url     : https://prove2.me/theorems/bfc52d15-d76c-4a4a-bea8-257241105ca1
-- title:
--   Column Families: qa brk Phi
-- statement:
--   The Column Families construction uses the qa brk Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/SBasis.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/SBasis.lean#L12-L14

import Definitions.hex_0e.hex_ee.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_StatementA
import Definitions.hex_93.hex_ec.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_ABridge
import Definitions.hex_25.hex_aa.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_SBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
open Formalism.GradedWeylDivisibility

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qa_brk_Phi {n : ℕ} [NeZero n] (mu : Fin n → ℤ) (I : TIdx mu) :
    brk mu I = qa_PhiZ n ((detU n ^ mu (lastIdx n) : (GLCoord ℤ n)ˣ) : GLCoord ℤ n) (qa_P ℤ I) := by sorry
