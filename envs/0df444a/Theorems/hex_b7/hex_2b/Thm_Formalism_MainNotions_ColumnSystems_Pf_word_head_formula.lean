-- Prove2me | Theorems.hex_b7.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_word_head_formula
-- name    : Formalism.MainNotions.ColumnSystems.Pf.word_head_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:05:20.106214+00:00
-- url     : https://prove2.me/theorems/b72b6fc4-782b-5ac8-ac6e-7cef0ad734a3
-- title:
--   Pf: word head formula
-- statement:
--   The Pf construction uses the word head formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymFamilyWordEqHeadMulMonomial.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymFamilyWordEqHeadMulMonomial.lean#L45-L52

import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
import Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.word_head_formula (L : LvDat C0 CE1 CE2 mu X β) (j : Fin (numSeg X.TT))
    (G : MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)) :
    L.head O j (L.lv j) G = (∏ i, EhatT O X (l2x C0 CE1 CE2 mu X β j i) (l2P C0 CE1 CE2 mu X β j i) ^ L.lv j i) *
      hTop O X (topEnd X j) ^ L.jp j * ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) G) := by sorry
