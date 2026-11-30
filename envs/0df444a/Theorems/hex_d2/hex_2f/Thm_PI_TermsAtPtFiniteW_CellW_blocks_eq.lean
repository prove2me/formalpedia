-- Prove2me | Theorems.hex_d2.hex_2f.Thm_PI_TermsAtPtFiniteW_CellW_blocks_eq
-- name    : PI.TermsAtPtFiniteW.CellW.blocks_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:55:29.770017+00:00
-- url     : https://prove2.me/theorems/d22f0dfe-0ab0-4211-8019-fbb50a108868
-- title:
--   Cell W: blocks eq
-- statement:
--   The Cell W construction uses the blocks eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBlock.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBlock.lean#L61-L65

import Mathlib
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Definitions.hex_0a.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S Matrix
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} {s n : ℕ}

theorem PI.TermsAtPtFiniteW.CellW.blocks_eq (M : Matrix (Fin (s + n)) (Fin (s + n)) K) :
    M.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (M.submatrix (Fin.castAdd n) (Fin.castAdd n)) (M.submatrix (Fin.castAdd n) (Fin.natAdd s))
        (M.submatrix (Fin.natAdd s) (Fin.castAdd n)) (M.submatrix (Fin.natAdd s) (Fin.natAdd s)) := by sorry
