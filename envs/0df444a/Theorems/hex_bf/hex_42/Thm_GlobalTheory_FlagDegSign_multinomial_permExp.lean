-- Prove2me | Theorems.hex_bf.hex_42.Thm_GlobalTheory_FlagDegSign_multinomial_permExp
-- name    : GlobalTheory.FlagDegSign.multinomial_permExp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:34:02.952786+00:00
-- url     : https://prove2.me/theorems/bf426145-96da-431a-94ad-7e46b91801e2
-- title:
--   Flag Deg Sign: multinomial perm Exp
-- statement:
--   The Flag Deg Sign construction uses the multinomial perm Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreePosRegularDominant.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreePosRegularDominant.lean#L22-L30

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagDegSign
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]

theorem GlobalTheory.FlagDegSign.multinomial_permExp (σ : ι → Equiv.Perm (Fin N)) :
    (permExp σ).multinomial = (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial := by sorry
