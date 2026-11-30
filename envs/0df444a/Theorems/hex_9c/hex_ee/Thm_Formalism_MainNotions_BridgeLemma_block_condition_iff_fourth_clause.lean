-- Prove2me | Theorems.hex_9c.hex_ee.Thm_Formalism_MainNotions_BridgeLemma_block_condition_iff_fourth_clause
-- name    : Formalism.MainNotions.BridgeLemma.block_condition_iff_fourth_clause
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:32.586157+00:00
-- url     : https://prove2.me/theorems/9cee507c-1354-52d1-9dd7-56e9d5e2448f
-- title:
--   Bridge Lemma: block condition iff fourth clause
-- statement:
--   The Bridge Lemma construction uses the block condition iff fourth clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L490-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L490-L496

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.block_condition_iff_fourth_clause (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (h6 : adm6 D) (h7 : adm7 D) (m s : ℕ) : G3blk δ M m s ↔ LocalModelsAtRemainingPrimes δ M m s := by sorry
